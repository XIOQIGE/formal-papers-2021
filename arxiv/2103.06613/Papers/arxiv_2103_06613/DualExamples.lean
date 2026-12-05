module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Löhne, Fangyuan Zhao, Lizhen Shao,
   "On the approximation error for approximating convex bodies using multiobjective
   optimization", arXiv:2103.06613, https://arxiv.org/abs/2103.06613, DOI:
   https://doi.org/10.23952/asvao.3.2021.3.08. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_06613.DualAlgorithm

import Mathlib.Analysis.Convex.Extreme

/-!
# Tightness Examples for the Dual Benson-Type Algorithm (`sec:dual`)

Formalization of both tightness examples in Section 4 (``) of Löhne–Zhao–Shao
(`arXiv:2103.06613`) for all dimensions `1 ≤ q`:

- **General `(MOCP)` tightness example** (`main.tex` L578–603): generators `dualExVec q i`
  (`x^1, ..., x^{q+1}`), perturbed point `dualExExtra q ε` (`x^0`), and `dualTightnessExample`
  (`dualTightnessExample_shifted`) executing `q` `DualStep.cut` iterations from
  `D₀ = initialDualOuter q (dualExVec q (Fin.last q))` to `D_q` followed by `DualStep.accept`
  steps to attain `d_H(P_inner, P) = ε √(q + 1)` (including the zero-sum-shifted version).
- **Convex projection `(CPP)` tightness example** (``, `main.tex` L698–748 &
  Figure `\ref{fig_d}`): simplex constraints `cppDualExConstraint q` with `ε = 1 / (q + 1)` and
  `exam_dual` terminating at `D₀ = initialDualOuter q (mocpLift 1 xBar)` with
  `Y_inner = {(1 / (q + 1)) e}` and `d_H(Y_inner, Y) = (1 / (q + 1)) √(q^2 + q - 1)`.

## Main declarations

- `Papers.arxiv_2103_06613.dualExVec`, `Papers.arxiv_2103_06613.dualExExtra`
- `Papers.arxiv_2103_06613.dualTightnessExample`,
  `Papers.arxiv_2103_06613.dualTightnessExample_shifted`
- `Papers.arxiv_2103_06613.cppDualExConstraint`, `Papers.arxiv_2103_06613.exam_dual`

## Source correspondence

- `main.tex` §4 (``): unnumbered `(MOCP)` tightness
  example (`L578-603`) and Example `` (`L698-748`, Figure `\ref{fig_d}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_06613

open Set
open scoped BigOperators Pointwise RealInnerProductSpace

/-! ### Shared helpers for H-polyhedron finiteness and dual accept-loop termination -/

section SharedHelpers

private lemma extremePoint_of_subset {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A B : Set E} {x : E} (hxA : x ∈ A.extremePoints ℝ) (hxB : x ∈ B) (hBA : B ⊆ A) :
    x ∈ B.extremePoints ℝ :=
  ⟨hxB, fun _ hx₁ _ hx₂ hseg ↦ hxA.2 (hBA hx₁) (hBA hx₂) hseg⟩

private lemma nonneg_of_forall_nonneg_add_mul' {a b : ℝ} (h : ∀ r : ℝ, 0 ≤ r → 0 ≤ a + r * b) :
    0 ≤ b := by
  by_contra hneg
  have hb : b < 0 := lt_of_not_ge hneg
  let r : ℝ := (|a| + 1) / (-b)
  have h1 := h r (div_nonneg (by positivity) (neg_pos.mpr hb).le)
  have hmul : r * b = -(|a| + 1) := by dsimp [r]; field_simp [hb.ne]
  linarith [le_abs_self a]

private lemma finite_extremePoints_of_dualOuter {q : ℕ}
    {S_alg : Finset (EuclideanSpace ℝ (Fin (q + 1)))} (hSne_alg : S_alg.Nonempty)
    {D : Set (EuclideanSpace ℝ (Fin (q + 1)))} (hDne : D.Nonempty)
    (hD_eq : D = {yStar | yStar ∈ dualFeasibleRegion q ∧ ∀ s ∈ S_alg, 0 ≤ coupling q s yStar}) :
    (D.extremePoints ℝ).Finite := by
  let ι := Fin (q + 1) ⊕ S_alg
  let a : ι → EuclideanSpace ℝ (Fin (q + 1)) := fun idx ↦ match idx with
    | Sum.inl k => Fin.lastCases
        (WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (fun _ : Fin q ↦ (-1 : ℝ)) (0 : ℝ)))
        (fun i ↦ EuclideanSpace.single i.castSucc (1 : ℝ)) k
    | Sum.inr s => WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
        (fun i : Fin q ↦ s.1 i.castSucc - s.1 (Fin.last q)) (-1 : ℝ))
  let c : ι → ℝ := fun idx ↦ match idx with
    | Sum.inl k => Fin.lastCases (-1 : ℝ) (fun _ ↦ (0 : ℝ)) k
    | Sum.inr s => -s.1 (Fin.last q)
  have ha_last (yStar : EuclideanSpace ℝ (Fin (q + 1))) :
      ⟪a (Sum.inl (Fin.last q)), yStar⟫ = -∑ i : Fin q, yStar i.castSucc := by
    dsimp only [a]; rw [Fin.lastCases_last, PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp [RCLike.inner_apply, Fin.snoc_castSucc, Fin.snoc_last]
  have ha_cast (i : Fin q) (yStar : EuclideanSpace ℝ (Fin (q + 1))) :
      ⟪a (Sum.inl i.castSucc), yStar⟫ = yStar i.castSucc := by
    dsimp only [a]; rw [Fin.lastCases_castSucc, PiLp.inner_apply]
    simp [PiLp.single_apply, RCLike.inner_apply]
  have ha_inr (s : S_alg) (yStar : EuclideanSpace ℝ (Fin (q + 1))) :
      ⟪a (Sum.inr s), yStar⟫ = coupling q s.1 yStar - s.1 (Fin.last q) := by
    dsimp only [a]; rw [coupling_eq_sum, PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp only [RCLike.inner_apply, conj_trivial, Fin.snoc_castSucc, Fin.snoc_last]
    have hsplit : ∑ x : Fin q, yStar x.castSucc * (s.1 x.castSucc - s.1 (Fin.last q)) =
        (∑ x : Fin q, s.1 x.castSucc * yStar x.castSucc) -
          s.1 (Fin.last q) * (∑ x : Fin q, yStar x.castSucc) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hsplit]; ring
  have hD_H : D = {x : EuclideanSpace ℝ (Fin (q + 1)) | ∀ idx : ι, c idx ≤ ⟪a idx, x⟫} := by
    rw [hD_eq]; ext yStar; simp only [Set.mem_ofPred_eq, mem_dualFeasibleRegion_iff]
    constructor
    · rintro ⟨hyT, hyS⟩ (k | s)
      · refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · have hlast := hyT (Fin.last q); rw [dualWeight_apply_last] at hlast
          dsimp only [c]; rw [Fin.lastCases_last, ha_last]; linarith
        · have hi := hyT i.castSucc; rw [dualWeight_apply_castSucc] at hi
          dsimp only [c]; rw [Fin.lastCases_castSucc, ha_cast]; exact hi
      · dsimp only [c]; rw [ha_inr]; linarith [hyS s.1 s.2]
    · intro h; refine ⟨fun k ↦ ?_, fun s hs ↦ ?_⟩
      · refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · have hlast := h (Sum.inl (Fin.last q)); dsimp only [c] at hlast
          rw [Fin.lastCases_last, ha_last] at hlast; rw [dualWeight_apply_last]; linarith
        · have hi := h (Sum.inl i.castSucc); dsimp only [c] at hi
          rw [Fin.lastCases_castSucc, ha_cast] at hi; rw [dualWeight_apply_castSucc]; exact hi
      · have hs' := h (Sum.inr ⟨s, hs⟩); dsimp only [c] at hs'
        rw [ha_inr ⟨s, hs⟩] at hs'; linarith
  have hrec : ∀ v ∈ (Set.recessionCone ℝ D : Set (EuclideanSpace ℝ (Fin (q + 1)))),
      (∀ i : Fin q, v i.castSucc = 0) ∧ v (Fin.last q) ≤ 0 := by
    intro v hv; obtain ⟨y₀, hy₀⟩ := hDne
    have hray : ∀ r : ℝ, 0 ≤ r → y₀ + r • v ∈ D := fun r hr ↦
      Set.mem_recessionCone.mp hv y₀ hy₀ r hr
    have hv_nn : ∀ i : Fin q, 0 ≤ v i.castSucc := fun i ↦
      nonneg_of_forall_nonneg_add_mul' (a := y₀ i.castSucc) fun r hr ↦ by
        have hmem := hray r hr; rw [hD_eq] at hmem
        have hi := (mem_dualFeasibleRegion_iff.mp hmem.1) i.castSucc
        simpa [dualWeight_apply_castSucc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hi
    have hv_sum_le : ∑ i : Fin q, v i.castSucc ≤ 0 := by
      have hneg : 0 ≤ -∑ i : Fin q, v i.castSucc :=
        nonneg_of_forall_nonneg_add_mul' (a := 1 - ∑ i : Fin q, y₀ i.castSucc) fun r hr ↦ by
          have hmem := hray r hr; rw [hD_eq] at hmem
          have hlast := (mem_dualFeasibleRegion_iff.mp hmem.1) (Fin.last q)
          rw [dualWeight_apply_last] at hlast
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum] at hlast
          linarith
      linarith
    have hv_cast0 : ∀ i : Fin q, v i.castSucc = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hv_nn j)).mp
        (le_antisymm hv_sum_le (Finset.sum_nonneg fun j _ ↦ hv_nn j)) i (Finset.mem_univ i)
    obtain ⟨s₀, hs₀⟩ := hSne_alg
    have hv_last_le : v (Fin.last q) ≤ 0 := by
      have hneg : 0 ≤ -v (Fin.last q) :=
        nonneg_of_forall_nonneg_add_mul' (a := coupling q s₀ y₀) fun r hr ↦ by
          have hmem := hray r hr; rw [hD_eq] at hmem
          have hcoupl := hmem.2 s₀ hs₀; rw [coupling_eq_sum] at hcoupl
          have hsum_eq : ∑ i : Fin q, s₀ i.castSucc * (y₀ + r • v) i.castSucc =
              ∑ i : Fin q, s₀ i.castSucc * y₀ i.castSucc :=
            Finset.sum_congr rfl fun i _ ↦ by simp [PiLp.add_apply, PiLp.smul_apply, hv_cast0 i]
          have hsum_eq2 : ∑ i : Fin q, (y₀ + r • v) i.castSucc = ∑ i : Fin q, y₀ i.castSucc :=
            Finset.sum_congr rfl fun i _ ↦ by simp [PiLp.add_apply, PiLp.smul_apply, hv_cast0 i]
          rw [hsum_eq, hsum_eq2] at hcoupl
          have hy₀_coupl := coupling_eq_sum q s₀ y₀
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hcoupl
          linarith
      linarith
    exact ⟨hv_cast0, hv_last_le⟩
  let f₀ : StrongDual ℝ (EuclideanSpace ℝ (Fin (q + 1))) :=
    -innerSL ℝ (EuclideanSpace.single (Fin.last q) (1 : ℝ))
  have hf₀ : ∀ v ∈ (Set.recessionCone ℝ
      {x : EuclideanSpace ℝ (Fin (q + 1)) | ∀ idx : ι, c idx ≤ ⟪a idx, x⟫} :
      Set (EuclideanSpace ℝ (Fin (q + 1)))), v ≠ 0 → 0 < f₀ v := by
    intro v hv hv0; rw [← hD_H] at hv; obtain ⟨hv_cast, hv_last⟩ := hrec v hv
    have hv_last_lt : v (Fin.last q) < 0 := lt_of_le_of_ne hv_last fun heq ↦ hv0 <| by
      ext k; refine Fin.lastCases heq (fun i ↦ hv_cast i) k
    have hf₀_val : f₀ v = -v (Fin.last q) := by
      dsimp only [f₀]; rw [neg_apply, innerSL_apply_apply, PiLp.inner_apply]
      simp [PiLp.single_apply, RCLike.inner_apply]
    linarith
  obtain ⟨hext_fin, _, _⟩ :=
    polyhedron_eq_convexHull_extremePoints_add_recessionCone a c (hD_H ▸ hDne) hf₀
  rwa [← hD_H] at hext_fin

private lemma exists_dualBensonResult_of_forall_accept {q n m : ℕ}
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1))}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ}
    {ε : ℝ} {wBar : EuclideanSpace ℝ (Fin (q + 1))} {xBar : EuclideanSpace ℝ (Fin n)}
    (hw_pos : ∀ k, 0 < wBar k) (hw_sum : ∑ k, wBar k = 1)
    (hxBar_opt : IsOptimalP1 Γ g wBar xBar)
    {D : Set (EuclideanSpace ℝ (Fin (q + 1)))}
    (hreach : Relation.ReflTransGen (DualStep Γ g ε) (initialDualOuter q (Γ xBar), ∅) (D, ∅))
    (hExt_fin : (D.extremePoints ℝ).Finite)
    (hacc : ∀ t ∈ D.extremePoints ℝ,
      ∃ x, IsOptimalP1 Γ g (dualWeight q t) x ∧ -ε ≤ coupling q (Γ x) t) :
    IsDualBensonResult Γ g ε D {y | ∀ yStar ∈ D, 0 ≤ coupling q y yStar} := by
  let F : Finset (EuclideanSpace ℝ (Fin (q + 1))) := hExt_fin.toFinset
  have hF_eq : (F : Set (EuclideanSpace ℝ (Fin (q + 1)))) = D.extremePoints ℝ :=
    hExt_fin.coe_toFinset
  have hsteps_acc : ∀ G : Finset (EuclideanSpace ℝ (Fin (q + 1))),
      (G : Set (EuclideanSpace ℝ (Fin (q + 1)))) ⊆ D.extremePoints ℝ →
      Relation.ReflTransGen (DualStep Γ g ε) (D, ∅)
        (D, (G : Set (EuclideanSpace ℝ (Fin (q + 1))))) := by
    intro G
    induction G using Finset.induction_on with
    | empty => intro _; rw [Finset.coe_empty]
    | @insert t G' htG' ih =>
      intro hG
      have hG' : (G' : Set _) ⊆ D.extremePoints ℝ := fun y hy ↦
        hG (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hy))
      have ht_ext : t ∈ D.extremePoints ℝ :=
        hG (Finset.mem_coe.mpr (Finset.mem_insert_self t G'))
      obtain ⟨x, hx_opt, hx_acc⟩ := hacc t ht_ext
      have ht_diff : t ∈ D.extremePoints ℝ \ (G' : Set _) :=
        ⟨ht_ext, fun hmem ↦ htG' (Finset.mem_coe.mp hmem)⟩
      rw [Finset.coe_insert]
      exact (ih hG').tail (DualStep.accept ht_diff hx_opt hx_acc)
  exact isDualBensonResult_iff.mpr ⟨wBar, xBar, (F : Set _),
    hw_pos, hw_sum, hxBar_opt, hreach.trans (hsteps_acc F hF_eq.subset), hF_eq.symm.subset, rfl⟩

private lemma exists_isOptimalP1_of_isCompact {q n m : ℕ}
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1)))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (hSne : (cppFeasible g).Nonempty) (hScomp : IsCompact (Γ '' cppFeasible g))
    (w : EuclideanSpace ℝ (Fin (q + 1))) :
    ∃ x, IsOptimalP1 Γ g w x := by
  obtain ⟨y₀, hy₀, hy₀_min⟩ :=
    hScomp.exists_isMinOn (hSne.image Γ) (innerSL ℝ w).continuous.continuousOn
  obtain ⟨x₀, hx₀, rfl⟩ := hy₀
  exact ⟨x₀, isOptimalP1_iff.mpr ⟨hx₀, fun x' hx' ↦ hy₀_min ⟨x', hx', rfl⟩⟩⟩

private lemma isExtendedConvex_indicator' {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} [DecidablePred (· ∈ S)] (hS : Convex ℝ S) :
    IsExtendedConvex (fun x ↦ if x ∈ S then (0 : WithTop ℝ) else ⊤) := by
  rw [isExtendedConvex_iff]
  intro x y a b ha hb hab
  have h0 : ((0 : ℝ) : WithTop ℝ) = 0 := rfl
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · have hxy : a • x + b • y ∈ S := hS hx hy ha hb hab
    simp only [hx, hy, hxy, ite_true, ← h0, WithTop.toEReal_coe, EReal.coe_zero, mul_zero,
      add_zero, le_rfl]
  · simp only [hy, ite_false, WithTop.toEReal_top]
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simp [hx]
    · have hterm1 : 0 ≤ (a : EReal) * (if x ∈ S then (0 : WithTop ℝ) else ⊤).toEReal := by
        by_cases hx' : x ∈ S
        · simp only [hx', ite_true, ← h0, WithTop.toEReal_coe, EReal.coe_zero, mul_zero, le_rfl]
        · simp [hx', mul_nonneg (EReal.coe_nonneg.mpr ha) le_top]
      rw [EReal.coe_mul_top_of_pos hb_pos, EReal.add_top_of_ne_bot]
      · exact le_top
      · exact ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hterm1)
  · simp only [hx, ite_false, WithTop.toEReal_top]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simp [hy]
    · have hterm2 : 0 ≤ (b : EReal) * (if y ∈ S then (0 : WithTop ℝ) else ⊤).toEReal := by
        by_cases hy' : y ∈ S
        · simp only [hy', ite_true, ← h0, WithTop.toEReal_coe, EReal.coe_zero, mul_zero, le_rfl]
        · simp [hy', mul_nonneg (EReal.coe_nonneg.mpr hb) le_top]
      rw [EReal.coe_mul_top_of_pos ha_pos, EReal.top_add_of_ne_bot]
      · exact le_top
      · exact ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hterm2)
  · simp only [hx, hy, ite_false, WithTop.toEReal_top]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simp
    · rw [EReal.coe_mul_top_of_pos ha_pos, EReal.top_add_of_ne_bot]
      · exact le_top
      · exact ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero
          (mul_nonneg (EReal.coe_nonneg.mpr hb) le_top))

end SharedHelpers

/-! ### Part A: Tightness example for general `(MOCP)` (`main.tex` L578–603) -/

section GeneralMOCPExample

/-- The `q + 1` generator vectors `x^{i+1} = (1 / (i + 1)) ∑_{j ≤ i} e^{j+1}` (`i : Fin (q + 1)`)
in `ℝ^{q+1}` from the general `(MOCP)` tightness example (`main.tex` L580). -/
noncomputable def dualExVec (q : ℕ) (i : Fin (q + 1)) : EuclideanSpace ℝ (Fin (q + 1)) :=
  (1 / ((i : ℝ) + 1)) • ∑ j ∈ Finset.Iic i, EuclideanSpace.single j (1 : ℝ)

/-- Definitional equality for `dualExVec`. -/
theorem dualExVec_def (q : ℕ) (i : Fin (q + 1)) :
    dualExVec q i =
      (1 / ((i : ℝ) + 1)) • ∑ j ∈ Finset.Iic i, EuclideanSpace.single j (1 : ℝ) := by rfl

@[simp]
theorem dualExVec_apply (q : ℕ) (i k : Fin (q + 1)) :
    dualExVec q i k = if k ≤ i then 1 / ((i : ℝ) + 1) else 0 := by
  rw [dualExVec_def, PiLp.smul_apply, smul_eq_mul]
  have hsum : (∑ j ∈ Finset.Iic i, EuclideanSpace.single j (1 : ℝ)) k =
      ∑ j ∈ Finset.Iic i, (EuclideanSpace.single j (1 : ℝ)) k := by
    induction Finset.Iic i using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum]
  by_cases hki : k ≤ i
  · rw [Finset.sum_eq_single k]
    · simp [hki]
    · intro j _ hjk; simp [hjk]
    · intro hnot; exact False.elim (hnot (Finset.mem_Iic.mpr hki))
  · have hsum0 : ∑ j ∈ Finset.Iic i, (EuclideanSpace.single j (1 : ℝ)) k = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hjk : k ≠ j := fun h ↦ hki (h ▸ Finset.mem_Iic.mp hj)
        simp [hjk]
    simp [hki]

theorem sum_dualExVec (q : ℕ) (i : Fin (q + 1)) :
    ∑ k : Fin (q + 1), dualExVec q i k = 1 := by
  have hfilt : Finset.univ.filter (· ≤ i) = Finset.Iic i := by ext j; simp
  simp_rw [dualExVec_apply, ← Finset.sum_filter, hfilt]
  have hcard : (Finset.Iic i).card = i.val + 1 := by simp [Fin.card_Iic]
  have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  simp [hcard, hi_pos.ne']

@[simp]
theorem dualExVec_last (q : ℕ) :
    dualExVec q (Fin.last q) = (1 / ((q : ℝ) + 1)) • allOnes (q + 1) := by
  ext k; simp [Fin.le_last k]

/-- The perturbed generator `x^0 = (1 / (q + 1)) ∑_{i=1}^{q+1} x^i - ε e` in `ℝ^{q+1}`
(`main.tex` L581). -/
noncomputable def dualExExtra (q : ℕ) (ε : ℝ) : EuclideanSpace ℝ (Fin (q + 1)) :=
  (1 / ((q : ℝ) + 1)) • (∑ i : Fin (q + 1), dualExVec q i) - ε • allOnes (q + 1)

/-- Definitional equality for `dualExExtra`. -/
theorem dualExExtra_def (q : ℕ) (ε : ℝ) :
    dualExExtra q ε =
      (1 / ((q : ℝ) + 1)) • (∑ i : Fin (q + 1), dualExVec q i) - ε • allOnes (q + 1) := by rfl

private lemma coupling_dualExExtra (q : ℕ) (ε : ℝ) (t : EuclideanSpace ℝ (Fin (q + 1))) :
    coupling q (dualExExtra q ε) t =
      (1 / ((q : ℝ) + 1)) * (∑ i : Fin (q + 1), coupling q (dualExVec q i) t) - ε := by
  rw [dualExExtra_def, sub_eq_add_neg, ← neg_smul, coupling_add_allOnes_left, coupling_def,
    inner_smul_right, inner_sum]
  have hcard : ∑ _ : Fin (q + 1), t (Fin.last q) = ((q : ℝ) + 1) * t (Fin.last q) := by simp
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  simp_rw [coupling_def, Finset.sum_sub_distrib, hcard]
  field_simp [hq1_pos.ne']; ring

private noncomputable def cutWeightIdx {q : ℕ} (k : Fin q) : Fin (q + 1) :=
  ⟨q - k.val, by omega⟩

private noncomputable def vCut (q : ℕ) (k : Fin q) : EuclideanSpace ℝ (Fin (q + 1)) :=
  if k.val = 0 then EuclideanSpace.single (Fin.last q) (1 / ((q : ℝ) + 1))
  else EuclideanSpace.single (cutWeightIdx k) (1 : ℝ) +
    EuclideanSpace.single (Fin.last q) (1 / ((q : ℝ) + 1))

private lemma dualWeight_vCut {q : ℕ} (k : Fin q) :
    dualWeight q (vCut q k) = EuclideanSpace.single (cutWeightIdx k) (1 : ℝ) := by
  ext j
  by_cases hk0 : k.val = 0
  · have hidx : cutWeightIdx k = Fin.last q := by ext; simp [cutWeightIdx, hk0]
    rw [hidx]; refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp [vCut, hk0, dualWeight_apply_last, Fin.castSucc_ne_last]
    · simp [vCut, hk0, dualWeight_apply_castSucc, Fin.castSucc_ne_last]
  · have hidx_ne_last : cutWeightIdx k ≠ Fin.last q := by
      intro h; have hv := congrArg Fin.val h; simp [cutWeightIdx] at hv; omega
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [dualWeight_apply_last, vCut, hk0, ite_false, PiLp.add_apply,
        PiLp.single_apply, Fin.castSucc_ne_last, add_zero, hidx_ne_last.symm]
      have hsum : ∑ i : Fin q, (if i.castSucc = cutWeightIdx k then (1 : ℝ) else 0) = 1 := by
        let i₀ : Fin q := ⟨q - k.val, by omega⟩
        have hi₀ : i₀.castSucc = cutWeightIdx k := by ext; simp [i₀, cutWeightIdx]
        rw [Finset.sum_eq_single i₀]
        · simp [hi₀]
        · intro i _ hne
          have hne' : i.castSucc ≠ cutWeightIdx k :=
            fun h ↦ hne (Fin.castSucc_inj.mp (h.trans hi₀.symm))
          simp [hne']
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      rw [hsum]; ring
    · simp [dualWeight_apply_castSucc, vCut, hk0, PiLp.single_apply, Fin.castSucc_ne_last]

private lemma vCut_last {q : ℕ} (k : Fin q) :
    vCut q k (Fin.last q) = 1 / ((q : ℝ) + 1) := by
  by_cases hk0 : k.val = 0
  · simp [vCut, hk0]
  · have hne : Fin.last q ≠ cutWeightIdx k := by
      intro h; have hv := congrArg Fin.val h; simp [cutWeightIdx] at hv; omega
    simp [vCut, hk0, hne]

private lemma vCut_mem_initialDualOuter {q : ℕ} (k : Fin q) :
    vCut q k ∈ initialDualOuter q (dualExVec q (Fin.last q)) := by
  rw [mem_initialDualOuter_iff]
  refine ⟨mem_dualFeasibleRegion_iff.mpr fun j ↦ ?_, ?_⟩
  · rw [dualWeight_vCut]; simp [PiLp.single_apply]; split_ifs <;> norm_num
  · rw [coupling_def, dualWeight_vCut, dualExVec_last, inner_smul_right,
      PiLp.inner_apply, vCut_last]
    have hsum : ∑ i : Fin (q + 1),
        ⟪(EuclideanSpace.single (cutWeightIdx k) (1 : ℝ)) i, allOnes (q + 1) i⟫ = 1 := by
      rw [Finset.sum_eq_single (cutWeightIdx k)]
      · simp
      · intro i _ hi; simp [hi]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    rw [hsum]; ring_nf; exact le_rfl

private lemma vCut_mem_extremePoints_initialDualOuter {q : ℕ} (k : Fin q) :
    vCut q k ∈ (initialDualOuter q (dualExVec q (Fin.last q))).extremePoints ℝ := by
  refine mem_extremePoints_iff_left.mpr ⟨vCut_mem_initialDualOuter k, fun t₁ ht₁ t₂ ht₂ hseg ↦ ?_⟩
  rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
  have hcoupl_bound : ∀ t ∈ initialDualOuter q (dualExVec q (Fin.last q)),
      t (Fin.last q) ≤ 1 / ((q : ℝ) + 1) := by
    intro t ht; rw [mem_initialDualOuter_iff] at ht; have h0 := ht.2
    rw [coupling_def, dualExVec_last, inner_smul_right, inner_dualWeight_allOnes] at h0
    linarith
  have ht₁_last : t₁ (Fin.last q) = 1 / ((q : ℝ) + 1) := by
    by_contra hne
    have hlt := lt_of_le_of_ne (hcoupl_bound t₁ ht₁) hne
    have h1 := mul_lt_mul_of_pos_left hlt ha
    have h2 := mul_le_mul_of_nonneg_left (hcoupl_bound t₂ ht₂) hb.le
    have hc := congrArg (fun z : EuclideanSpace ℝ (Fin (q + 1)) ↦ z (Fin.last q)) hcomb
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vCut_last] at hc
    have hsum_ab : a * (1 / ((q : ℝ) + 1)) + b * (1 / ((q : ℝ) + 1)) = 1 / ((q : ℝ) + 1) := by
      rw [← add_mul, hab, one_mul]
    linarith
  rw [mem_initialDualOuter_iff, mem_dualFeasibleRegion_iff] at ht₁ ht₂
  by_cases hk0 : k.val = 0
  · have ht₁_cast : ∀ i : Fin q, t₁ i.castSucc = 0 := fun i ↦ by
      have hi1 : 0 ≤ t₁ i.castSucc := by simpa [dualWeight_apply_castSucc] using ht₁.1 i.castSucc
      have hi2 : 0 ≤ t₂ i.castSucc := by simpa [dualWeight_apply_castSucc] using ht₂.1 i.castSucc
      have hc := congrArg (fun z : EuclideanSpace ℝ (Fin (q + 1)) ↦ z i.castSucc) hcomb
      simp only [vCut, hk0, ite_true, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply, Fin.castSucc_ne_last, ite_false] at hc
      by_contra hne
      have h1 := mul_pos ha (lt_of_le_of_ne hi1 (Ne.symm hne))
      have h2 := mul_nonneg hb.le hi2
      linarith
    ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [ht₁_last, vCut_last]
    · rw [ht₁_cast i]; simp [vCut, hk0, Fin.castSucc_ne_last]
  · let i₀ : Fin q := ⟨q - k.val, by omega⟩
    have hi₀_eq : i₀.castSucc = cutWeightIdx k := by ext; simp [i₀, cutWeightIdx]
    have ht₁_other : ∀ i : Fin q, i ≠ i₀ → t₁ i.castSucc = 0 := fun i hi ↦ by
      have hne : i.castSucc ≠ cutWeightIdx k :=
        fun h ↦ hi (Fin.castSucc_inj.mp (h.trans hi₀_eq.symm))
      have hi1 : 0 ≤ t₁ i.castSucc := by simpa [dualWeight_apply_castSucc] using ht₁.1 i.castSucc
      have hi2 : 0 ≤ t₂ i.castSucc := by simpa [dualWeight_apply_castSucc] using ht₂.1 i.castSucc
      have hc := congrArg (fun z : EuclideanSpace ℝ (Fin (q + 1)) ↦ z i.castSucc) hcomb
      simp only [vCut, hk0, ite_false, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply, Fin.castSucc_ne_last, hne, add_zero] at hc
      by_contra hne0
      have h1 := mul_pos ha (lt_of_le_of_ne hi1 (Ne.symm hne0))
      have h2 := mul_nonneg hb.le hi2
      linarith
    have ht₁_i₀ : t₁ i₀.castSucc = 1 := by
      have hle1 : t₁ i₀.castSucc ≤ 1 := by
        have hlast := ht₁.1 (Fin.last q); rw [dualWeight_apply_last] at hlast
        have hsingle := Finset.single_le_sum (fun j _ ↦ show 0 ≤ t₁ j.castSucc by
          simpa [dualWeight_apply_castSucc] using ht₁.1 j.castSucc) (Finset.mem_univ i₀)
        linarith
      have hle2 : t₂ i₀.castSucc ≤ 1 := by
        have hlast := ht₂.1 (Fin.last q); rw [dualWeight_apply_last] at hlast
        have hsingle := Finset.single_le_sum (fun j _ ↦ show 0 ≤ t₂ j.castSucc by
          simpa [dualWeight_apply_castSucc] using ht₂.1 j.castSucc) (Finset.mem_univ i₀)
        linarith
      have hc := congrArg (fun z : EuclideanSpace ℝ (Fin (q + 1)) ↦ z i₀.castSucc) hcomb
      rw [hi₀_eq] at hc
      simp only [vCut, hk0, ite_false, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply, ite_true] at hc
      have hne_last : i₀.castSucc ≠ Fin.last q := Fin.castSucc_ne_last i₀
      rw [← hi₀_eq] at hc
      simp only [hne_last, ite_false, add_zero] at hc
      by_contra hne1
      have h1 := mul_lt_mul_of_pos_left (lt_of_le_of_ne hle1 hne1) ha
      have h2 := mul_le_mul_of_nonneg_left hle2 hb.le
      simp only [mul_one] at h1 h2
      linarith
    ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [ht₁_last, vCut_last]
    · by_cases hi : i = i₀
      · subst hi; rw [ht₁_i₀, hi₀_eq]
        simp only [vCut, hk0, ite_false, PiLp.add_apply, PiLp.single_apply, ite_true]
        have hne_last : i₀.castSucc ≠ Fin.last q := Fin.castSucc_ne_last i₀
        rw [← hi₀_eq]; simp [hne_last]
      · have hne : i.castSucc ≠ cutWeightIdx k :=
          fun h ↦ hi (Fin.castSucc_inj.mp (h.trans hi₀_eq.symm))
        rw [ht₁_other i hi]; simp [vCut, hk0, hne, Fin.castSucc_ne_last]

private lemma coupling_dualExVec_vCut {q : ℕ} (r m : Fin q) :
    coupling q (dualExVec q ⟨q - 1 - r.val, by omega⟩) (vCut q m) =
      if r.val < m.val then 1 / ((q : ℝ) - (r : ℝ)) - 1 / ((q : ℝ) + 1)
      else -1 / ((q : ℝ) + 1) := by
  rw [coupling_def, dualWeight_vCut, vCut_last, PiLp.inner_apply]
  have hsum : ∑ j : Fin (q + 1),
      ⟪(EuclideanSpace.single (cutWeightIdx m) (1 : ℝ)) j,
        dualExVec q ⟨q - 1 - r.val, by omega⟩ j⟫ =
      dualExVec q ⟨q - 1 - r.val, by omega⟩ (cutWeightIdx m) := by
    rw [Finset.sum_eq_single (cutWeightIdx m)]
    · simp
    · intro j _ hj; simp [hj]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  rw [hsum, dualExVec_apply]
  have hle_iff : cutWeightIdx m ≤ (⟨q - 1 - r.val, by omega⟩ : Fin (q + 1)) ↔ r.val < m.val := by
    simp only [Fin.le_iff_val_le_val, cutWeightIdx]; omega
  by_cases hrm : r.val < m.val
  · have h1 : cutWeightIdx m ≤ (⟨q - 1 - r.val, by omega⟩ : Fin (q + 1)) := hle_iff.mpr hrm
    have hval : ((⟨q - 1 - r.val, by omega⟩ : Fin (q + 1)) : ℝ) + 1 = (q : ℝ) - (r : ℝ) := by
      change ((q - 1 - r.val : ℕ) : ℝ) + 1 = (q : ℝ) - (r : ℝ)
      rw [Nat.cast_sub (show r.val ≤ q - 1 by omega), Nat.cast_sub (show 1 ≤ q by omega),
        Nat.cast_one]
      ring
    simp only [hrm, ite_true, h1, hval]
  · have h1 : ¬ cutWeightIdx m ≤ (⟨q - 1 - r.val, by omega⟩ : Fin (q + 1)) :=
      fun h ↦ hrm (hle_iff.mp h)
    simp only [hrm, ite_false, h1]; ring

private lemma generalEx_init_and_cut_bounds {q : ℕ} (hq : 1 ≤ q) {ε : ℝ}
    (hε₁ : ε ≤ 1 / (8 * ((q : ℝ) + 1) ^ 2)) :
    let S : Set (EuclideanSpace ℝ (Fin (q + 1))) :=
      convexHull ℝ (insert (dualExExtra q ε) (Set.range (dualExVec q)))
    let wBar : EuclideanSpace ℝ (Fin (q + 1)) :=
      (1 - 1 / (4 * ((q : ℝ) + 1))) • EuclideanSpace.single 0 1 +
        (1 / (4 * ((q : ℝ) + 1) ^ 2)) • allOnes (q + 1)
    (∀ k, 0 < wBar k) ∧ ∑ k, wBar k = 1 ∧
      (∀ x' ∈ S, ⟪wBar, dualExVec q (Fin.last q)⟫ ≤ ⟪wBar, x'⟫) ∧
      ∀ (k : Fin q) (x' : EuclideanSpace ℝ (Fin (q + 1))), x' ∈ S →
        ⟪dualWeight q (vCut q k), dualExVec q ⟨q - 1 - k.val, by omega⟩⟫ ≤
          ⟪dualWeight q (vCut q k), x'⟫ := by
  intro S wBar
  let Q : ℝ := (q : ℝ) + 1
  have hQ_ge : (2 : ℝ) ≤ Q := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    dsimp [Q]; linarith
  have hQ_pos : 0 < Q := by linarith
  have hwBar_apply (k : Fin (q + 1)) :
      wBar k = (if k = 0 then 1 - 1 / (4 * Q) else 0) + 1 / (4 * Q ^ 2) := by
    simp [wBar, Q, PiLp.single_apply]
  have hw_pos : ∀ k, 0 < wBar k := fun k ↦ by
    rw [hwBar_apply]; split_ifs
    · have h1 : 1 / (4 * Q) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h2 : 0 < 1 / (4 * Q ^ 2) := by positivity
      linarith
    · positivity
  have hw_sum : ∑ k : Fin (q + 1), wBar k = 1 := by
    simp_rw [hwBar_apply, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    push_cast; change 1 - 1 / (4 * Q) + Q * (1 / (4 * Q ^ 2)) = 1
    field_simp [hQ_pos.ne']; ring
  have hinner_wBar (z : EuclideanSpace ℝ (Fin (q + 1))) :
      ⟪wBar, z⟫ = (1 - 1 / (4 * Q)) * z 0 + (1 / (4 * Q ^ 2)) * ∑ k : Fin (q + 1), z k := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, hwBar_apply, mul_add, mul_ite, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [← Finset.sum_mul]
    ring
  have hinner_last : ⟪wBar, dualExVec q (Fin.last q)⟫ =
      (1 - 1 / (4 * Q)) * (1 / Q) + 1 / (4 * Q ^ 2) := by
    rw [hinner_wBar, dualExVec_apply, sum_dualExVec]
    simp only [Fin.zero_le, ite_true, Fin.val_last]
    dsimp [Q]; ring
  have hvec_le (i : Fin (q + 1)) :
      ⟪wBar, dualExVec q (Fin.last q)⟫ ≤ ⟪wBar, dualExVec q i⟫ := by
    rw [hinner_last, hinner_wBar, sum_dualExVec, dualExVec_apply]
    simp only [Fin.zero_le, ite_true, mul_one]
    have h1 : 0 ≤ 1 - 1 / (4 * Q) := by
      have : 1 / (4 * Q) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    have h2 : 1 / Q ≤ 1 / ((i : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : (i : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
      dsimp [Q]; linarith
    nlinarith
  have hwBar_S : ∀ x' ∈ S, ⟪wBar, dualExVec q (Fin.last q)⟫ ≤ ⟪wBar, x'⟫ := by
    have hconv : Convex ℝ {x | ⟪wBar, dualExVec q (Fin.last q)⟫ ≤ ⟪wBar, x⟫} := by
      intro x₁ hx₁ x₂ hx₂ a b ha hb hab
      rw [Set.mem_ofPred_eq, inner_add_right, inner_smul_right, inner_smul_right]
      calc ⟪wBar, dualExVec q (Fin.last q)⟫
          = a * ⟪wBar, dualExVec q (Fin.last q)⟫ + b * ⟪wBar, dualExVec q (Fin.last q)⟫ := by
              rw [← add_mul, hab, one_mul]
        _ ≤ a * ⟪wBar, x₁⟫ + b * ⟪wBar, x₂⟫ :=
              add_le_add (mul_le_mul_of_nonneg_left hx₁ ha) (mul_le_mul_of_nonneg_left hx₂ hb)
    refine fun x' hx' ↦ convexHull_min ?_ hconv hx'
    rintro y (rfl | ⟨i, rfl⟩)
    · rw [Set.mem_ofPred_eq, dualExExtra_def, inner_sub_right, inner_smul_right, inner_sum,
        inner_smul_right, inner_allOnes_right, hw_sum, mul_one]
      have h0_val : ⟪wBar, dualExVec q 0⟫ = 1 - 1 / (4 * Q) + 1 / (4 * Q ^ 2) := by
        simp [hinner_wBar, Q]
      have hsum_ge : ⟪wBar, dualExVec q 0⟫ + (q : ℝ) * ⟪wBar, dualExVec q (Fin.last q)⟫ ≤
          ∑ i : Fin (q + 1), ⟪wBar, dualExVec q i⟫ := by
        rw [Fin.sum_univ_succ]; refine add_le_add le_rfl ?_
        have hconst : ∑ _ : Fin q, ⟪wBar, dualExVec q (Fin.last q)⟫ =
            (q : ℝ) * ⟪wBar, dualExVec q (Fin.last q)⟫ := by simp
        rw [← hconst]; exact Finset.sum_le_sum fun j _ ↦ hvec_le j.succ
      have hdiff_ge : 1 / (2 * Q ^ 2) ≤
          (1 / Q) * (⟪wBar, dualExVec q 0⟫ - ⟪wBar, dualExVec q (Fin.last q)⟫) := by
        rw [h0_val, hinner_last]
        have hrewrite : (1 / Q) * ((1 - 1 / (4 * Q) + 1 / (4 * Q ^ 2)) -
            ((1 - 1 / (4 * Q)) * (1 / Q) + 1 / (4 * Q ^ 2))) =
            ((4 * Q - 1) * (Q - 1)) / (4 * Q ^ 3) := by field_simp [hQ_pos.ne']; ring
        rw [hrewrite, div_le_div_iff₀ (by positivity) (by positivity)]
        have hq1 : 1 ≤ Q - 1 := by linarith
        have hq4 : 4 * Q ≤ (4 * Q - 1) * 2 := by linarith
        have hq_sq : Q ^ 2 ≤ Q ^ 2 * (Q - 1) := le_mul_of_one_le_right (sq_nonneg Q) hq1
        nlinarith
      have heps_lt : ε ≤ 1 / (2 * Q ^ 2) := by
        refine hε₁.trans ?_; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have hq_eq : (q : ℝ) = Q - 1 := by dsimp [Q]; ring
      have h1 := mul_le_mul_of_nonneg_left hsum_ge (show 0 ≤ 1 / Q by positivity)
      have hid : (1 / Q) * (⟪wBar, dualExVec q 0⟫ + (q : ℝ) * ⟪wBar, dualExVec q (Fin.last q)⟫) =
          ⟪wBar, dualExVec q (Fin.last q)⟫ +
            (1 / Q) * (⟪wBar, dualExVec q 0⟫ - ⟪wBar, dualExVec q (Fin.last q)⟫) := by
        rw [hq_eq]; field_simp [hQ_pos.ne']; ring
      change ⟪wBar, dualExVec q (Fin.last q)⟫ ≤
        (1 / Q) * (∑ i : Fin (q + 1), ⟪wBar, dualExVec q i⟫) - ε
      linarith
    · exact hvec_le i
  refine ⟨hw_pos, hw_sum, hwBar_S, fun k x' hx' ↦ ?_⟩
  have hinner_single (z : EuclideanSpace ℝ (Fin (q + 1))) :
      ⟪dualWeight q (vCut q k), z⟫ = z (cutWeightIdx k) := by
    rw [dualWeight_vCut, PiLp.inner_apply, Finset.sum_eq_single (cutWeightIdx k)]
    · simp
    · intro j _ hj; simp [hj]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have hx_val : ⟪dualWeight q (vCut q k), dualExVec q ⟨q - 1 - k.val, by omega⟩⟫ = 0 := by
    rw [hinner_single, dualExVec_apply]
    have hnot : ¬ cutWeightIdx k ≤ (⟨q - 1 - k.val, by omega⟩ : Fin (q + 1)) := by
      simp only [Fin.le_iff_val_le_val, cutWeightIdx]; omega
    simp [hnot]
  rw [hx_val]
  have hconv : Convex ℝ {x | 0 ≤ ⟪dualWeight q (vCut q k), x⟫} := fun x₁ hx₁ x₂ hx₂ a b ha hb _ ↦ by
    rw [Set.mem_ofPred_eq, inner_add_right, inner_smul_right, inner_smul_right]
    exact add_nonneg (mul_nonneg ha hx₁) (mul_nonneg hb hx₂)
  refine convexHull_min ?_ hconv hx'
  rintro y (rfl | ⟨i, rfl⟩)
  · rw [Set.mem_ofPred_eq, hinner_single, dualExExtra_def, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.smul_apply, smul_eq_mul, allOnes_apply, mul_one]
    have hsum_apply : (∑ i : Fin (q + 1), dualExVec q i) (cutWeightIdx k) =
        ∑ i : Fin (q + 1), dualExVec q i (cutWeightIdx k) := by
      induction (Finset.univ : Finset (Fin (q + 1))) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hsum_apply]
    have hterm_last : 1 / Q ≤ ∑ i : Fin (q + 1), dualExVec q i (cutWeightIdx k) := by
      have hsingle := Finset.single_le_sum (fun i _ ↦ show 0 ≤ dualExVec q i (cutWeightIdx k) by
        rw [dualExVec_apply]; split_ifs <;> positivity) (Finset.mem_univ (Fin.last q))
      have hlast_eq : dualExVec q (Fin.last q) (cutWeightIdx k) = 1 / Q := by
        rw [dualExVec_apply]; simp [Fin.le_last, Q]
      linarith
    have heps_le : ε ≤ 1 / Q ^ 2 := by
      refine hε₁.trans ?_; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hmul : 1 / Q ^ 2 ≤
        (1 / ((q : ℝ) + 1)) * ∑ i : Fin (q + 1), dualExVec q i (cutWeightIdx k) := by
      change 1 / Q ^ 2 ≤ (1 / Q) * _
      have h1 := mul_le_mul_of_nonneg_left hterm_last (show 0 ≤ 1 / Q by positivity)
      have hsq : (1 / Q) * (1 / Q) = 1 / Q ^ 2 := by ring
      linarith
    linarith
  · rw [Set.mem_ofPred_eq, hinner_single, dualExVec_apply]; split_ifs <;> positivity

/-- General `(MOCP)` dual tightness example (`main.tex` L578–603):
for any `1 ≤ q` and `0 < ε ≤ 1 / (8 (q + 1)^2)`, starting from
`D₀ = initialDualOuter q (dualExVec q (Fin.last q))`, the dual Benson algorithm executes `q`
`DualStep.cut` iterations producing `D_q` and then `DualStep.accept` iterations to output
`P_inner = upperImage (convexHull ℝ (Set.range (dualExVec q)))`, attaining the worst-case
Hausdorff bound `d_H(P_inner, upperImage S) = ε √(q + 1)`. -/
theorem dualTightnessExample {q : ℕ} (hq : 1 ≤ q) {ε : ℝ}
    [DecidablePred (· ∈ convexHull ℝ (insert (dualExExtra q ε) (Set.range (dualExVec q))))]
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / (8 * ((q : ℝ) + 1) ^ 2)) :
    let S : Set (EuclideanSpace ℝ (Fin (q + 1))) :=
      convexHull ℝ (insert (dualExExtra q ε) (Set.range (dualExVec q)))
    let g₀ : EuclideanSpace ℝ (Fin (q + 1)) → WithTop ℝ :=
      fun x ↦ if x ∈ S then (0 : WithTop ℝ) else ⊤
    let D_q : Set (EuclideanSpace ℝ (Fin (q + 1))) :=
      {yStar | yStar ∈ dualFeasibleRegion q ∧
        ∀ i : Fin (q + 1), 0 ≤ coupling q (dualExVec q i) yStar}
    let P_inner : Set (EuclideanSpace ℝ (Fin (q + 1))) :=
      upperImage (convexHull ℝ (Set.range (dualExVec q)))
    (∀ i, IsExtendedConvex (![g₀] i)) ∧
      cppFeasible ![g₀] = S ∧
      S.Nonempty ∧ IsCompact S ∧ Convex ℝ (upperImage S) ∧
      IsDualBensonResult id ![g₀] ε D_q P_inner ∧
      Metric.hausdorffDist P_inner (upperImage S) = ε * √((q : ℝ) + 1) := by
  intro S g₀ D_q P_inner
  let Q : ℝ := (q : ℝ) + 1
  have hQ_pos : 0 < Q := by positivity
  have hS_conv : Convex ℝ S := convex_convexHull ℝ _
  have hg₀_conv : ∀ i, IsExtendedConvex (![g₀] i) := fun i ↦ by
    fin_cases i; exact isExtendedConvex_indicator' hS_conv
  have hfeas_eq : cppFeasible ![g₀] = S := by
    ext x
    simp only [mem_cppFeasible_iff, Fin.forall_fin_one, Matrix.cons_val_zero, g₀]
    by_cases hx : x ∈ S <;> simp [hx]
  have hSne : S.Nonempty := ⟨dualExVec q 0, subset_convexHull ℝ _ (Or.inr ⟨0, rfl⟩)⟩
  have hScomp : IsCompact S :=
    ((Set.finite_range (dualExVec q)).insert (dualExExtra q ε)).isCompact_convexHull (𝕜 := ℝ)
  have hPconv : Convex ℝ (upperImage S) := convex_upperImage_of_convex hS_conv
  obtain ⟨hw_pos, hw_sum, hwBar_S, hcut_S⟩ := generalEx_init_and_cut_bounds hq hε₁
  let xBar : EuclideanSpace ℝ (Fin (q + 1)) := dualExVec q (Fin.last q)
  have hxBar_opt : IsOptimalP1 id ![g₀] _ xBar :=
    isOptimalP1_iff.mpr ⟨hfeas_eq.symm ▸ subset_convexHull ℝ _ (Or.inr ⟨Fin.last q, rfl⟩),
      fun x' hx' ↦ hwBar_S x' (hfeas_eq.subset hx')⟩
  let D_prefix : ℕ → Set (EuclideanSpace ℝ (Fin (q + 1))) := fun m ↦
    initialDualOuter q xBar ∩
      ⋂ (r : Fin q) (_ : r.val < m),
        {yStar | 0 ≤ coupling q (dualExVec q ⟨q - 1 - r.val, by omega⟩) yStar}
  have hcut_reach : ∀ m (hm : m ≤ q),
      Relation.ReflTransGen (DualStep id ![g₀] ε) (initialDualOuter q xBar, ∅) (D_prefix m, ∅) := by
    intro m
    induction m with
    | zero => intro _; have h0 : D_prefix 0 = initialDualOuter q xBar := by ext; simp [D_prefix]
              rw [h0]
    | succ m ih =>
      intro hm; have hm_lt : m < q := Nat.lt_of_succ_le hm
      let k : Fin q := ⟨m, hm_lt⟩
      have hv_in : vCut q k ∈ D_prefix m := by
        refine ⟨vCut_mem_initialDualOuter k, Set.mem_iInter₂.mpr fun r hr ↦ ?_⟩
        rw [Set.mem_ofPred_eq, coupling_dualExVec_vCut]
        have hrm : r.val < k.val := hr
        simp only [hrm, ite_true, sub_nonneg]
        refine one_div_le_one_div_of_le (by
          have : (r : ℝ) < (q : ℝ) := by exact_mod_cast r.isLt
          linarith) ?_
        have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
        linarith
      have hv_ext : vCut q k ∈ (D_prefix m).extremePoints ℝ \ ∅ :=
        ⟨extremePoint_of_subset (vCut_mem_extremePoints_initialDualOuter k) hv_in
          Set.inter_subset_left, Set.notMem_empty _⟩
      have hxk_opt : IsOptimalP1 id ![g₀] (dualWeight q (vCut q k))
          (dualExVec q ⟨q - 1 - k.val, by omega⟩) :=
        isOptimalP1_iff.mpr
          ⟨hfeas_eq.symm ▸ subset_convexHull ℝ _ (Or.inr ⟨⟨q - 1 - k.val, by omega⟩, rfl⟩),
           fun x' hx' ↦ hcut_S k x' (hfeas_eq.subset hx')⟩
      have hxk_cut : coupling q (id (dualExVec q ⟨q - 1 - k.val, by omega⟩)) (vCut q k) < -ε := by
        rw [id_eq, coupling_dualExVec_vCut]; simp only [lt_irrefl, ite_false]
        have hQ_ge : 2 ≤ Q := by dsimp [Q]; exact_mod_cast Nat.succ_le_succ hq
        have hq_sq : Q < 8 * Q ^ 2 := by nlinarith
        have heps_lt : ε < 1 / Q := hε₁.trans_lt (one_div_lt_one_div_of_lt hQ_pos hq_sq)
        rw [neg_div]
        exact neg_lt_neg heps_lt
      have hnext : D_prefix (m + 1) =
          D_prefix m ∩ {yStar | 0 ≤ coupling q (dualExVec q ⟨q - 1 - m, by omega⟩) yStar} := by
        ext yStar; simp only [D_prefix, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨h0, hall⟩; exact ⟨⟨h0, fun r hr ↦ hall r (Nat.lt_succ_of_lt hr)⟩,
            hall k (Nat.lt_succ_self m)⟩
        · rintro ⟨⟨h0, hprev⟩, hcur⟩; refine ⟨h0, fun r hr ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
          · exact hprev r hlt
          · have hrk : r = k := Fin.ext heq; subst hrk; exact hcur
      rw [hnext]; exact (ih hm_lt.le).tail (DualStep.cut hv_ext hxk_opt hxk_cut)
  have hDq_eq : D_prefix q = D_q := by
    ext yStar; simp only [D_prefix, D_q, Set.mem_inter_iff, mem_initialDualOuter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hyT, hlast⟩, hprev⟩; refine ⟨hyT, fun i ↦ ?_⟩
      by_cases hi : i = Fin.last q
      · subst hi; exact hlast
      · have hi_lt : i.val < q := by
          have := i.isLt; have hne : i.val ≠ q := fun h ↦ hi (Fin.ext h); omega
        let r : Fin q := ⟨q - 1 - i.val, by omega⟩
        have hir : (⟨q - 1 - r.val, by omega⟩ : Fin (q + 1)) = i := by ext; dsimp [r]; omega
        have h := hprev r r.isLt; rwa [hir] at h
    · rintro ⟨hyT, hall⟩; exact ⟨⟨hyT, hall (Fin.last q)⟩, fun r _ ↦ hall ⟨q - 1 - r.val, by omega⟩⟩
  let tHat : EuclideanSpace ℝ (Fin (q + 1)) := (1 / Q) • allOnes (q + 1)
  have htHat_dw : dualWeight q tHat = (1 / Q) • allOnes (q + 1) := by
    ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [dualWeight_apply_last, tHat, PiLp.smul_apply, smul_eq_mul, allOnes_apply, mul_one,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      dsimp [Q]; field_simp [hQ_pos.ne']; ring
    · simp [dualWeight_apply_castSucc, tHat]
  have htHat_coupl_vec : ∀ i : Fin (q + 1), coupling q (dualExVec q i) tHat = 0 := fun i ↦ by
    rw [coupling_def, htHat_dw, real_inner_smul_left, inner_allOnes_left, sum_dualExVec]
    simp only [tHat, PiLp.smul_apply, smul_eq_mul, allOnes_apply, mul_one]; ring
  have htHat_mem : tHat ∈ D_q := ⟨mem_dualFeasibleRegion_iff.mpr fun j ↦ by
    rw [htHat_dw]; simp [hQ_pos.le], fun i ↦ (htHat_coupl_vec i).ge⟩
  let S_alg : Finset (EuclideanSpace ℝ (Fin (q + 1))) := Finset.univ.image (dualExVec q)
  have hDq_fin_form :
      D_q = {yStar | yStar ∈ dualFeasibleRegion q ∧ ∀ s ∈ S_alg, 0 ≤ coupling q s yStar} := by
    ext yStar; simp [D_q, S_alg]
  have hDq_ext_fin : (D_q.extremePoints ℝ).Finite :=
    finite_extremePoints_of_dualOuter
      (Finset.univ_nonempty.image (dualExVec q)) ⟨tHat, htHat_mem⟩ hDq_fin_form
  have hDq_acc : ∀ t ∈ D_q.extremePoints ℝ,
      ∃ x, IsOptimalP1 id ![g₀] (dualWeight q t) x ∧ -ε ≤ coupling q (id x) t := by
    intro t ht
    obtain ⟨x, hx_opt⟩ := exists_isOptimalP1_of_isCompact id ![g₀]
      (hfeas_eq.symm ▸ hSne) (by simpa [hfeas_eq] using hScomp) (dualWeight q t)
    have hxS : x ∈ S := hfeas_eq ▸ (isOptimalP1_iff.mp hx_opt).1
    have htDq : t ∈ D_q := extremePoints_subset ht
    have hconv : Convex ℝ {y | -ε ≤ coupling q y t} := fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ by
      rw [Set.mem_ofPred_eq, coupling_convexCombo_left q y₁ y₂ t hab]
      calc -ε = a * (-ε) + b * (-ε) := by rw [← add_mul, hab, one_mul]
        _ ≤ a * coupling q y₁ t + b * coupling q y₂ t :=
              add_le_add (mul_le_mul_of_nonneg_left hy₁ ha) (mul_le_mul_of_nonneg_left hy₂ hb)
    have hS_acc : ∀ y ∈ S, -ε ≤ coupling q y t := by
      refine convexHull_min ?_ hconv
      rintro y (rfl | ⟨i, rfl⟩)
      · rw [Set.mem_ofPred_eq, coupling_dualExExtra]
        have hsum_nn : 0 ≤ ∑ i : Fin (q + 1), coupling q (dualExVec q i) t :=
          Finset.sum_nonneg fun i _ ↦ htDq.2 i
        have hmul_nn :
            0 ≤ (1 / ((q : ℝ) + 1)) * ∑ i : Fin (q + 1), coupling q (dualExVec q i) t :=
          mul_nonneg (by positivity) hsum_nn
        linarith
      · rw [Set.mem_ofPred_eq]; linarith [htDq.2 i, hε₀]
    exact ⟨x, hx_opt, hS_acc x hxS⟩
  have hres_raw := exists_dualBensonResult_of_forall_accept hw_pos hw_sum hxBar_opt
    (hDq_eq ▸ hcut_reach q le_rfl) hDq_ext_fin hDq_acc
  have hPinner_eq : {y | ∀ yStar ∈ D_q, 0 ≤ coupling q y yStar} = P_inner := by
    have heq : {y | ∀ yStar ∈ D_q, 0 ≤ coupling q y yStar} =
        {y | ∀ yStar : EuclideanSpace ℝ (Fin (q + 1)),
          (∀ i, 0 ≤ dualWeight q yStar i) → (∀ s ∈ S_alg, 0 ≤ coupling q s yStar) →
            0 ≤ coupling q y yStar} := by
      ext y; simp [D_q, S_alg, mem_dualFeasibleRegion_iff]
    rw [heq, setOf_forall_coupling_nonneg_eq_convexHull_add_nonnegOrthant
      (Finset.univ_nonempty.image (dualExVec q))]
    simp [P_inner, upperImage_def]
  have hres : IsDualBensonResult id ![g₀] ε D_q P_inner := hPinner_eq ▸ hres_raw
  have hSne_id : (id '' cppFeasible ![g₀]).Nonempty := by
    rw [Set.image_id, hfeas_eq]; exact hSne
  have hScomp_id : IsCompact (id '' cppFeasible ![g₀]) := by
    rw [Set.image_id, hfeas_eq]; exact hScomp
  have hPconv_id : Convex ℝ (upperImage (id '' cppFeasible ![g₀])) := by
    rw [Set.image_id, hfeas_eq]; exact hPconv
  have hdist_le : Metric.hausdorffDist P_inner (upperImage S) ≤ ε * √((q : ℝ) + 1) := by
    have h := prop_douter hSne_id hScomp_id hPconv_id hε₀ hres; rwa [Set.image_id, hfeas_eq] at h
  have hed_ne_top : Metric.hausdorffEDist (upperImage S) P_inner ≠ ⊤ := by
    have hadd := prop_dual hSne_id hScomp_id hres
    have hsub := pInner_subset_upperImage hSne_id hScomp_id hPconv_id hres
    rw [Set.image_id, hfeas_eq] at hadd hsub
    rw [Metric.hausdorffEDist_comm]
    exact (hausdorffEDist_ne_top_and_hausdorffDist_le_of_add_subset
      (ε • allOnes (q + 1)) hadd hsub).1
  have hPinner_ne : P_inner.Nonempty :=
    ⟨dualExVec q 0, subset_upperImage _ (subset_convexHull ℝ _ ⟨0, rfl⟩)⟩
  have hextra_mem : dualExExtra q ε ∈ upperImage S :=
    subset_upperImage S (subset_convexHull ℝ _ (Or.inl rfl))
  have hdist_ge : ε * √((q : ℝ) + 1) ≤ Metric.hausdorffDist P_inner (upperImage S) := by
    rw [Metric.hausdorffDist_comm]
    refine le_hausdorffDist_of_mem_forall_le hextra_mem hPinner_ne hed_ne_top fun y hy ↦ ?_
    have hy_coupl : 0 ≤ coupling q y tHat := (hPinner_eq.symm ▸ hy) tHat htHat_mem
    rw [coupling_def, htHat_dw, real_inner_smul_left, inner_allOnes_left] at hy_coupl
    simp only [tHat, PiLp.smul_apply, smul_eq_mul, allOnes_apply, mul_one] at hy_coupl
    have hy_sum : 1 ≤ ∑ i : Fin (q + 1), y i := by
      have h1 : 1 / Q ≤ (1 / Q) * ∑ i : Fin (q + 1), y i := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hQ_pos.le
      have hmul : Q * (1 / Q) = 1 := by field_simp [hQ_pos.ne']
      rw [← mul_assoc, hmul, one_mul] at h2
      linarith
    have hextra_sum : ∑ i : Fin (q + 1), dualExExtra q ε i = 1 - ε * Q := by
      have hinner : ⟪allOnes (q + 1), dualExExtra q ε⟫ = ∑ i : Fin (q + 1), dualExExtra q ε i :=
        inner_allOnes_left _
      rw [← hinner, dualExExtra_def, inner_sub_right, inner_smul_right, inner_sum,
        inner_smul_right, inner_allOnes_left]
      simp only [inner_allOnes_left, sum_dualExVec, allOnes_apply, mul_one, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]
      push_cast; field_simp [hQ_pos.ne']; ring
    have hinner_ge : ε * Q ≤ ⟪allOnes (q + 1), y - dualExExtra q ε⟫ := by
      rw [inner_allOnes_left]
      have hsub : ∑ i : Fin (q + 1), (y - dualExExtra q ε) i =
          (∑ i : Fin (q + 1), y i) - ∑ i : Fin (q + 1), dualExExtra q ε i := by
        simp [Finset.sum_sub_distrib]
      rw [hsub, hextra_sum]; linarith
    have hcs : ⟪allOnes (q + 1), y - dualExExtra q ε⟫ ≤
        ‖allOnes (q + 1)‖ * ‖y - dualExExtra q ε‖ :=
      (Real.le_norm_self _).trans (norm_inner_le_norm _ _)
    have hnorm_all : ‖allOnes (q + 1)‖ = √Q := by
      rw [norm_allOnes, Nat.cast_add, Nat.cast_one]
    rw [hnorm_all] at hcs
    have hsqrt_pos : 0 < √Q := Real.sqrt_pos.mpr hQ_pos
    have hmul_le : ε * Q ≤ √Q * dist (dualExExtra q ε) y := by
      rw [dist_eq_norm' (dualExExtra q ε) y]; exact hinner_ge.trans hcs
    have hsq : √Q ^ 2 = Q := Real.sq_sqrt hQ_pos.le
    have hdiv : ε * √Q = (ε * Q) / √Q := by field_simp [hsqrt_pos.ne']; linarith
    change ε * √Q ≤ dist (dualExExtra q ε) y
    rw [hdiv, div_le_iff₀' hsqrt_pos]; exact hmul_le
  refine ⟨hg₀_conv, hfeas_eq, hSne, hScomp, hPconv, hres, le_antisymm hdist_le hdist_ge⟩

/-- Zero-sum-shifted variant of `dualTightnessExample` (`main.tex`
L602): translating `S` and `P_inner` by `-(1 / (q + 1)) e` preserves the exact worst-case
Hausdorff distance `d_H(P_inner', upperImage S') = ε √(q + 1)` while centering the unperturbed
simplex on the zero-sum hyperplane `H`. -/
theorem dualTightnessExample_shifted {q : ℕ} (hq : 1 ≤ q) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / (8 * ((q : ℝ) + 1) ^ 2)) :
    let cShift : EuclideanSpace ℝ (Fin (q + 1)) := (1 / ((q : ℝ) + 1)) • allOnes (q + 1)
    let S : Set (EuclideanSpace ℝ (Fin (q + 1))) :=
      convexHull ℝ (insert (dualExExtra q ε) (Set.range (dualExVec q)))
    let S' : Set (EuclideanSpace ℝ (Fin (q + 1))) := (fun x ↦ x - cShift) '' S
    let P_inner' : Set (EuclideanSpace ℝ (Fin (q + 1))) :=
      (fun y ↦ y - cShift) '' upperImage (convexHull ℝ (Set.range (dualExVec q)))
    (∀ i : Fin (q + 1), dualExVec q i - cShift ∈ zeroSumHyperplane q) ∧
      Convex ℝ S' ∧ S'.Nonempty ∧ IsCompact S' ∧
      P_inner' = upperImage ((fun x ↦ x - cShift) '' convexHull ℝ (Set.range (dualExVec q))) ∧
      Metric.hausdorffDist P_inner' (upperImage S') = ε * √((q : ℝ) + 1) := by
  intro cShift S S' P_inner'
  classical
  obtain ⟨_, _, hSne, hScomp, _, _, hdist⟩ := dualTightnessExample hq hε₀ hε₁
  have hQ_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hH : ∀ i : Fin (q + 1), dualExVec q i - cShift ∈ zeroSumHyperplane q := fun i ↦ by
    rw [mem_zeroSumHyperplane_iff]
    simp only [PiLp.sub_apply, Finset.sum_sub_distrib, sum_dualExVec, cShift, PiLp.smul_apply,
      smul_eq_mul, allOnes_apply, mul_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    push_cast; field_simp [hQ_pos.ne']; ring
  have hS'_conv : Convex ℝ S' := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ a b ha hb hab
    refine ⟨a • x₁ + b • x₂, (convex_convexHull ℝ _) hx₁ hx₂ ha hb hab, ?_⟩
    calc a • x₁ + b • x₂ - cShift
        = a • x₁ + b • x₂ - (a + b) • cShift := by rw [hab, one_smul]
      _ = a • (x₁ - cShift) + b • (x₂ - cShift) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hupper_eq : upperImage S' = (fun y ↦ y - cShift) '' upperImage S := by
    ext y; simp only [S', upperImage_def, Set.mem_image, Set.mem_add]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, r, hr, rfl⟩; exact ⟨s + r, ⟨s, hs, r, hr, rfl⟩, by abel⟩
    · rintro ⟨_, ⟨s, hs, r, hr, rfl⟩, rfl⟩; exact ⟨s - cShift, ⟨s, hs, rfl⟩, r, hr, by abel⟩
  have hPinner'_eq :
      P_inner' = upperImage ((fun x ↦ x - cShift) '' convexHull ℝ (Set.range (dualExVec q))) := by
    ext y; simp only [P_inner', upperImage_def, Set.mem_image, Set.mem_add]
    constructor
    · rintro ⟨_, ⟨s, hs, r, hr, rfl⟩, rfl⟩; exact ⟨s - cShift, ⟨s, hs, rfl⟩, r, hr, by abel⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, r, hr, rfl⟩; exact ⟨s + r, ⟨s, hs, r, hr, rfl⟩, by abel⟩
  have hisom : Isometry (fun y : EuclideanSpace ℝ (Fin (q + 1)) ↦ y - cShift) :=
    Isometry.of_dist_eq fun x y ↦ dist_sub_right x y cShift
  refine ⟨hH, hS'_conv, hSne.image _, hScomp.image (continuous_id.sub continuous_const),
    hPinner'_eq, ?_⟩
  rw [hupper_eq]; dsimp only [Metric.hausdorffDist]; rw [Metric.hausdorffEDist_image hisom]
  exact hdist

end GeneralMOCPExample

/-! ### Part B: Tightness example for `(CPP)` (`exam:dual`, `main.tex` L698–748 & Figure `fig_d`) -/

section CPPDualExample

/-- The `q + 1` affine constraint functions `g_i(x) = -x_i` (`1 ≤ i ≤ q`) and
`g_{q+1}(x) = ∑_{i=1}^q x_i - 1` defining the standard simplex `X = {x ≥ 0 | e^T x ≤ 1}` in
Example `` (`main.tex` L700). -/
noncomputable def cppDualExConstraint (q : ℕ) :
    Fin (q + 1) → EuclideanSpace ℝ (Fin q) → WithTop ℝ := fun j x ↦
  if h : j.val < q then ((-x ⟨j.val, h⟩ : ℝ) : WithTop ℝ)
  else ((∑ i : Fin q, x i - 1 : ℝ) : WithTop ℝ)

/-- Definitional equality for `cppDualExConstraint`. -/
theorem cppDualExConstraint_def (q : ℕ) (j : Fin (q + 1)) (x : EuclideanSpace ℝ (Fin q)) :
    cppDualExConstraint q j x =
      if h : j.val < q then ((-x ⟨j.val, h⟩ : ℝ) : WithTop ℝ)
      else ((∑ i : Fin q, x i - 1 : ℝ) : WithTop ℝ) := by rfl

@[simp]
theorem cppDualExConstraint_castSucc (q : ℕ) (i : Fin q) (x : EuclideanSpace ℝ (Fin q)) :
    cppDualExConstraint q i.castSucc x = ((-x i : ℝ) : WithTop ℝ) := by
  dsimp only [cppDualExConstraint]; simp [i.isLt]

@[simp]
theorem cppDualExConstraint_last (q : ℕ) (x : EuclideanSpace ℝ (Fin q)) :
    cppDualExConstraint q (Fin.last q) x = ((∑ i : Fin q, x i - 1 : ℝ) : WithTop ℝ) := by
  dsimp only [cppDualExConstraint]; simp

theorem isExtendedConvex_cppDualExConstraint (q : ℕ) (j : Fin (q + 1)) :
    IsExtendedConvex (cppDualExConstraint q j) := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · have heq : cppDualExConstraint q (Fin.last q) =
        fun x ↦ ((∑ i : Fin q, x i - 1 : ℝ) : WithTop ℝ) :=
      funext fun x ↦ cppDualExConstraint_last q x
    rw [heq]
    refine isExtendedConvex_coe ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    exact (calc a * ∑ i : Fin q, x i + b * ∑ i : Fin q, y i - 1
        = a * ∑ i : Fin q, x i + b * ∑ i : Fin q, y i - (a + b) * 1 := by rw [hab, one_mul]
      _ = a * (∑ i : Fin q, x i - 1) + b * (∑ i : Fin q, y i - 1) := by ring).le
  · have heq : cppDualExConstraint q i.castSucc = fun x ↦ ((-x i : ℝ) : WithTop ℝ) :=
      funext fun x ↦ cppDualExConstraint_castSucc q i x
    rw [heq]
    refine isExtendedConvex_coe ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith

theorem cppFeasible_cppDualExConstraint (q : ℕ) :
    cppFeasible (cppDualExConstraint q) =
      {x : EuclideanSpace ℝ (Fin q) | (∀ i, 0 ≤ x i) ∧ ∑ i : Fin q, x i ≤ 1} := by
  ext x
  simp only [mem_cppFeasible_iff, Fin.forall_fin_succ', cppDualExConstraint_castSucc,
    cppDualExConstraint_last, WithTop.coe_le_zero, neg_nonpos, sub_nonpos, Set.mem_ofPred_eq]

private lemma toEuclideanLin_one_apply {q : ℕ} (x : EuclideanSpace ℝ (Fin q)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin q) (Fin q) ℝ) x = x := by
  ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin]

theorem cppImage_one_cppDualExConstraint (q : ℕ) :
    cppImage (1 : Matrix (Fin q) (Fin q) ℝ) (cppDualExConstraint q) =
      cppFeasible (cppDualExConstraint q) := by
  ext y; simp [mem_cppImage_iff]

theorem isConvexBody_cppDualExConstraint (q : ℕ) :
    Convex.IsConvexBody (cppFeasible (cppDualExConstraint q)) := by
  rw [cppFeasible_cppDualExConstraint]
  let X : Set (EuclideanSpace ℝ (Fin q)) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i : Fin q, x i ≤ 1}
  have hX_conv : Convex ℝ X := fun x hx y hy a b ha hb hab ↦ ⟨fun i ↦
    add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    calc a * ∑ i : Fin q, x i + b * ∑ i : Fin q, y i
        ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
            (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = 1 := by linarith⟩
  have hX_closed : IsClosed X := by
    have heq : X = (⋂ i : Fin q, {x : EuclideanSpace ℝ (Fin q) | 0 ≤ x i}) ∩
        {x : EuclideanSpace ℝ (Fin q) | ∑ i : Fin q, x i ≤ 1} := by ext x; simp [X]
    rw [heq]; refine IsClosed.inter (isClosed_iInter fun i ↦
      isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)) ?_
    refine isClosed_le ?_ continuous_const
    have hc : ∀ i : Fin q, Continuous (fun x : EuclideanSpace ℝ (Fin q) ↦ x i) :=
      fun i ↦ PiLp.continuous_apply 2 _ i
    fun_prop
  have hX_bdd : Bornology.IsBounded X := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨(q : ℝ), fun x hx ↦ ?_⟩
    have hx_le1 : ∀ i : Fin q, x i ≤ 1 := fun i ↦
      (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)).trans hx.2
    have hsq : ‖x‖ ^ 2 ≤ (q : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : Fin q, ‖x i‖ ^ 2 ≤ 1 := fun i ↦ by
        rw [Real.norm_of_nonneg (hx.1 i)]; nlinarith [hx.1 i, hx_le1 i]
      calc ∑ i : Fin q, ‖x i‖ ^ 2
          ≤ ∑ _ : Fin q, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (q : ℝ) := by simp
        _ ≤ (q : ℝ) ^ 2 := by
            have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
            rcases eq_or_lt_of_le hq_nn with h0 | hpos
            · simp [← h0]
            · have h1 : (1 : ℝ) ≤ (q : ℝ) := by
                exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hpos)
              nlinarith
    exact le_of_sq_le_sq hsq (Nat.cast_nonneg _)
  have hX_int : (interior X).Nonempty := by
    let Q : ℝ := (q : ℝ) + 1
    have hQ_pos : 0 < Q := by positivity
    let c : EuclideanSpace ℝ (Fin q) := (1 / (2 * Q)) • allOnes q
    let r : ℝ := 1 / (4 * Q ^ 2)
    have hr_pos : 0 < r := by positivity
    have hball_sub : Metric.ball c r ⊆ interior X := by
      refine interior_maximal (fun x hx ↦ ?_) Metric.isOpen_ball
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have hcoord_abs : ∀ i : Fin q, |x i - c i| < r := fun i ↦
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x - c) i).trans_lt hx
      have hr_le : r ≤ 1 / (2 * Q) := by
        have hQ_ge1 : 1 ≤ Q := by
          dsimp [Q]; linarith [show (0 : ℝ) ≤ (q : ℝ) from Nat.cast_nonneg _]
        have h2Q : 2 * Q ≤ 4 * Q ^ 2 := by nlinarith
        exact one_div_le_one_div_of_le (by positivity) h2Q
      refine ⟨fun i ↦ ?_, ?_⟩
      · have h1 := (abs_lt.mp (hcoord_abs i)).1
        have hci : c i = 1 / (2 * Q) := by simp [c]
        linarith
      · have hsum_le : ∑ i : Fin q, x i ≤ ∑ i : Fin q, (1 / (2 * Q) + r) :=
          Finset.sum_le_sum fun i _ ↦ by
            have h1 := (abs_lt.mp (hcoord_abs i)).2
            have hci : c i = 1 / (2 * Q) := by simp [c]
            linarith
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum_le
        have hq_lt : (q : ℝ) < Q := by dsimp [Q]; linarith
        have h1 : (q : ℝ) * (1 / (2 * Q)) ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have h2 : (q : ℝ) * (1 / (4 * Q ^ 2)) ≤ 1 / 4 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        have hbound : (q : ℝ) * (1 / (2 * Q) + r) ≤ 1 := by dsimp [r]; linarith
        linarith
    exact ⟨c, hball_sub (Metric.mem_ball_self hr_pos)⟩
  exact ⟨hX_conv, Metric.isCompact_of_isClosed_isBounded hX_closed hX_bdd, hX_int⟩

/-- Example `` (`main.tex` L698–748 & Figure
`\ref{fig_d}`): for any `1 ≤ q` and `ε = 1 / (q + 1)`, solving the `(MOCP)` associated with
`X = Y = {x ∈ ℝ^q | x ≥ 0, e^T x ≤ 1}` initialized from `wBar = (1 / (q + 1)) e` and
`xBar = (1 / (q + 1)) e` terminates at `D₀ = initialDualOuter q (mocpLift 1 xBar)` with
`P_inner = {mocpLift 1 xBar} + ℝ^{q+1}_+`, `Y_inner = {(1 / (q + 1)) e}`, and attains the exact
worst-case `(CPP)` Hausdorff distance `d_H(Y_inner, Y) = (1 / (q + 1)) √(q^2 + q - 1)`. -/
theorem exam_dual {q : ℕ} (hq : 1 ≤ q) :
    let ε : ℝ := 1 / ((q : ℝ) + 1)
    let g := cppDualExConstraint q
    let G : Matrix (Fin q) (Fin q) ℝ := 1
    let xBar : EuclideanSpace ℝ (Fin q) := (1 / ((q : ℝ) + 1)) • allOnes q
    let D₀ : Set (EuclideanSpace ℝ (Fin (q + 1))) := initialDualOuter q (mocpLift G xBar)
    let P_inner : Set (EuclideanSpace ℝ (Fin (q + 1))) := upperImage {mocpLift G xBar}
    let Y_inner : Set (EuclideanSpace ℝ (Fin q)) :=
      dropLast q '' (P_inner ∩ zeroSumHyperplane q)
    IsDualBensonResult (mocpLift G) g ε D₀ P_inner ∧
      Y_inner = {xBar} ∧
      Metric.hausdorffDist Y_inner (cppImage G g) = ε * √((q : ℝ) ^ 2 + q - 1) := by
  intro ε g G xBar D₀ P_inner Y_inner
  let Q : ℝ := (q : ℝ) + 1
  have hQ_pos : 0 < Q := by positivity
  have hε_pos : 0 < ε := div_pos zero_lt_one hQ_pos
  have hX : Convex.IsConvexBody (cppFeasible g) := isConvexBody_cppDualExConstraint q
  let wBar : EuclideanSpace ℝ (Fin (q + 1)) := (1 / Q) • allOnes (q + 1)
  have hw_pos : ∀ k, 0 < wBar k := fun k ↦ by simp [wBar, hQ_pos]
  have hw_sum : ∑ k : Fin (q + 1), wBar k = 1 := by
    simp only [wBar, PiLp.smul_apply, smul_eq_mul, allOnes_apply, mul_one, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    push_cast; change Q * (1 / Q) = 1; field_simp [hQ_pos.ne']
  have hxBar_mem : xBar ∈ cppFeasible g := by
    rw [cppFeasible_cppDualExConstraint]
    refine ⟨fun i ↦ ?_, ?_⟩
    · simp only [xBar, PiLp.smul_apply, smul_eq_mul, allOnes_apply, mul_one]
      exact div_nonneg zero_le_one hQ_pos.le
    · simp only [xBar, PiLp.smul_apply, smul_eq_mul, allOnes_apply, mul_one, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]
      change (q : ℝ) * (1 / Q) ≤ 1; rw [mul_one_div, div_le_one hQ_pos]
      dsimp [Q]; linarith
  have hinner_wBar (x : EuclideanSpace ℝ (Fin q)) : ⟪wBar, mocpLift G x⟫ = 0 := by
    rw [real_inner_smul_left, inner_allOnes_left, mocpLift_def, sum_liftToZeroSum, mul_zero]
  have hxBar_opt : IsOptimalP1 (mocpLift G) g wBar xBar :=
    isOptimalP1_iff.mpr ⟨hxBar_mem, fun x' _ ↦ by simp [hinner_wBar]⟩
  have hlift_xBar_cast (i : Fin q) : mocpLift G xBar i.castSucc = 1 / Q := by
    simp [G, mocpLift_def, xBar, Q]
  have hlift_xBar_last : mocpLift G xBar (Fin.last q) = -(q : ℝ) / Q := by
    simp only [G, mocpLift_def, toEuclideanLin_one_apply, liftToZeroSum_apply_last, xBar,
      PiLp.smul_apply, smul_eq_mul, allOnes_apply, mul_one, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    change -((q : ℝ) * (1 / Q)) = -(q : ℝ) / Q; ring
  have hD₀_bound : ∀ t ∈ D₀, ∀ x ∈ cppFeasible g, -ε ≤ coupling q (mocpLift G x) t := by
    intro t ht x hx
    rw [mem_initialDualOuter_iff, mem_dualFeasibleRegion_iff] at ht
    rw [cppFeasible_cppDualExConstraint] at hx
    have ht_nn : ∀ i : Fin q, 0 ≤ t i.castSucc := fun i ↦ by
      simpa [dualWeight_apply_castSucc] using ht.1 i.castSucc
    have ht_sum : ∑ i : Fin q, t i.castSucc ≤ 1 := by
      have hlast := ht.1 (Fin.last q); rw [dualWeight_apply_last] at hlast; linarith
    have ht_last : -(t (Fin.last q)) ≥ (q : ℝ) / Q - ∑ i : Fin q, t i.castSucc := by
      have h0 := ht.2; rw [coupling_eq_sum, hlift_xBar_last] at h0
      have hsum1 : ∑ i : Fin q, mocpLift G xBar i.castSucc * t i.castSucc =
          (1 / Q) * ∑ i : Fin q, t i.castSucc := by simp_rw [hlift_xBar_cast, ← Finset.mul_sum]
      rw [hsum1] at h0
      have hq_eq : (q : ℝ) = Q - 1 := by dsimp [Q]; ring
      have hid : (1 / Q) * (∑ i : Fin q, t i.castSucc) +
          (-(q : ℝ) / Q) * (1 - ∑ i : Fin q, t i.castSucc) =
          (∑ i : Fin q, t i.castSucc) - (q : ℝ) / Q := by
        rw [hq_eq]; field_simp [hQ_pos.ne']; ring
      linarith
    rw [coupling_eq_sum]
    have hlift_x_cast (i : Fin q) : mocpLift G x i.castSucc = x i := by simp [G, mocpLift_def]
    have hlift_x_last : mocpLift G x (Fin.last q) = -∑ i : Fin q, x i := by simp [G, mocpLift_def]
    simp_rw [hlift_x_cast, hlift_x_last]
    have h1 : 0 ≤ ∑ i : Fin q, x i * t i.castSucc :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx.1 i) (ht_nn i)
    have h2 : -(1 - ∑ i : Fin q, t i.castSucc) ≤
        (-∑ i : Fin q, x i) * (1 - ∑ i : Fin q, t i.castSucc) := by
      have hsub_nn : 0 ≤ 1 - ∑ i : Fin q, t i.castSucc := sub_nonneg.mpr ht_sum
      nlinarith [hx.2]
    have hq_diff : (q : ℝ) / Q - 1 = -ε := by dsimp [ε, Q]; field_simp [hQ_pos.ne']; ring
    linarith
  have hD₀_fin_form :
      D₀ = {yStar | yStar ∈ dualFeasibleRegion q ∧
        ∀ s ∈ ({mocpLift G xBar} : Finset _), 0 ≤ coupling q s yStar} := by
    ext yStar; simp [D₀, mem_initialDualOuter_iff]
  have hD₀_ne : D₀.Nonempty := by
    let t₀ : EuclideanSpace ℝ (Fin (q + 1)) :=
      WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (fun _ : Fin q ↦ 1 / Q) (0 : ℝ))
    have ht₀_cast (i : Fin q) : t₀ i.castSucc = 1 / Q := by simp [t₀]
    have ht₀_last : t₀ (Fin.last q) = 0 := by simp [t₀]
    refine ⟨t₀, (mem_initialDualOuter_iff).mpr ⟨mem_dualFeasibleRegion_iff.mpr fun k ↦ ?_, ?_⟩⟩
    · refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · rw [dualWeight_apply_last]
        simp_rw [ht₀_cast]
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        change 0 ≤ 1 - (q : ℝ) * (1 / Q)
        have hq_eq : (q : ℝ) = Q - 1 := by dsimp [Q]; ring
        rw [hq_eq]; field_simp [hQ_pos.ne']; linarith
      · rw [dualWeight_apply_castSucc, ht₀_cast]; exact div_nonneg zero_le_one hQ_pos.le
    · rw [coupling_eq_sum]
      simp_rw [hlift_xBar_cast, ht₀_cast]
      rw [hlift_xBar_last, ht₀_last]
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, sub_zero]
      change 0 ≤ (q : ℝ) * ((1 / Q) * (1 / Q)) + -(q : ℝ) / Q * (1 - (q : ℝ) * (1 / Q))
      have hq_eq : (q : ℝ) = Q - 1 := by dsimp [Q]; ring
      rw [hq_eq]; field_simp [hQ_pos.ne']; ring_nf; rfl
  have hD₀_ext_fin : (D₀.extremePoints ℝ).Finite :=
    finite_extremePoints_of_dualOuter (Finset.singleton_nonempty _) hD₀_ne hD₀_fin_form
  have hD₀_acc : ∀ t ∈ D₀.extremePoints ℝ,
      ∃ x, IsOptimalP1 (mocpLift G) g (dualWeight q t) x ∧ -ε ≤ coupling q (mocpLift G x) t := by
    intro t ht
    obtain ⟨x, hx_opt⟩ := exists_isOptimalP1_of_isCompact (mocpLift G) g
      hX.nonempty (isCompact_mocpLift_image G hX.isCompact) (dualWeight q t)
    exact ⟨x, hx_opt, hD₀_bound t (extremePoints_subset ht) x (isOptimalP1_iff.mp hx_opt).1⟩
  have hres_raw := exists_dualBensonResult_of_forall_accept hw_pos hw_sum hxBar_opt
    Relation.ReflTransGen.refl hD₀_ext_fin hD₀_acc
  have hPinner_eq : {y | ∀ yStar ∈ D₀, 0 ≤ coupling q y yStar} = P_inner := by
    have heq : {y | ∀ yStar ∈ D₀, 0 ≤ coupling q y yStar} =
        {y | ∀ yStar : EuclideanSpace ℝ (Fin (q + 1)),
          (∀ i, 0 ≤ dualWeight q yStar i) →
          (∀ s ∈ ({mocpLift G xBar} : Finset _), 0 ≤ coupling q s yStar) →
            0 ≤ coupling q y yStar} := by
      ext y; simp [D₀, mem_initialDualOuter_iff, mem_dualFeasibleRegion_iff]
    rw [heq, setOf_forall_coupling_nonneg_eq_convexHull_add_nonnegOrthant
      (Finset.singleton_nonempty _)]
    simp [P_inner, upperImage_def]
  have hres : IsDualBensonResult (mocpLift G) g ε D₀ P_inner := hPinner_eq ▸ hres_raw
  have hYinner_eq : Y_inner = {xBar} := by
    ext y
    simp only [Y_inner, mem_dropLast_inter_zeroSumHyperplane_iff, P_inner, upperImage_def,
      Set.mem_add, Set.mem_singleton_iff, exists_eq_left]
    constructor
    · rintro ⟨r, hr, heq⟩; rw [mem_nonnegOrthant_iff] at hr
      have hsum_r : ∑ k : Fin (q + 1), r k = 0 := by
        have h1 := sum_liftToZeroSum q y
        have h2 : ∑ k : Fin (q + 1), mocpLift G xBar k = 0 :=
          mem_zeroSumHyperplane_iff.mp (mocpLift_mem_zeroSumHyperplane G xBar)
        rw [← heq] at h1; simp only [PiLp.add_apply, Finset.sum_add_distrib, h2, zero_add] at h1
        exact h1
      have hr0 : r = 0 := by
        ext k
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hr j)).mp hsum_r k (Finset.mem_univ k)
      rw [hr0, add_zero] at heq
      have hdrop := congrArg (dropLast q) heq
      simpa [G, mocpLift_def] using hdrop.symm
    · rintro rfl; exact ⟨0, zero_mem_nonnegOrthant (q + 1), by simp [G, mocpLift_def]⟩
  have hdist_le : Metric.hausdorffDist Y_inner (cppImage G g) ≤ ε * √((q : ℝ) ^ 2 + q - 1) :=
    (hausdorffDist_dual_cpp hq hX hε_pos hres).2
  have hY_body : Convex.IsConvexBody (cppImage G g) := by
    rw [cppImage_one_cppDualExConstraint]; exact hX
  have hed_ne_top : Metric.hausdorffEDist (cppImage G g) Y_inner ≠ ⊤ := by
    obtain ⟨R, hR⟩ := hY_body.isCompact.isBounded.exists_norm_le
    let B : ℝ := max R ‖xBar‖
    have hed_le : Metric.hausdorffEDist (cppImage G g) Y_inner ≤ ENNReal.ofReal (2 * B) := by
      refine Metric.hausdorffEDist_le_of_mem_edist ?_ ?_
      · intro a ha
        refine ⟨xBar, hYinner_eq ▸ Set.mem_singleton xBar, ?_⟩
        have h1 : ‖a‖ ≤ B := (hR a ha).trans (le_max_left R ‖xBar‖)
        have h2 : ‖xBar‖ ≤ B := le_max_right R ‖xBar‖
        rw [edist_dist, dist_eq_norm, ENNReal.ofReal_le_ofReal_iff (by
          have : 0 ≤ ‖a‖ := norm_nonneg a; linarith)]
        exact (norm_sub_le a xBar).trans (by linarith)
      · intro b hb; rw [hYinner_eq, Set.mem_singleton_iff] at hb; subst hb
        obtain ⟨a₀, ha₀⟩ := hY_body.nonempty; refine ⟨a₀, ha₀, ?_⟩
        have h1 : ‖a₀‖ ≤ B := (hR a₀ ha₀).trans (le_max_left R ‖xBar‖)
        have h2 : ‖xBar‖ ≤ B := le_max_right R ‖xBar‖
        rw [edist_dist, dist_eq_norm, ENNReal.ofReal_le_ofReal_iff (by
          have : 0 ≤ ‖xBar‖ := norm_nonneg xBar; linarith)]
        exact (norm_sub_le xBar a₀).trans (by linarith)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hed_le
  let i₀ : Fin q := ⟨0, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin q) := EuclideanSpace.single i₀ (1 : ℝ)
  have he₀_mem : e₀ ∈ cppImage G g := by
    rw [cppImage_one_cppDualExConstraint, cppFeasible_cppDualExConstraint]
    refine ⟨fun i ↦ ?_, ?_⟩
    · simp [e₀, PiLp.single_apply]; split_ifs <;> norm_num
    · simp [e₀, PiLp.single_apply]
  have hrad_nn : 0 ≤ (q : ℝ) ^ 2 + q - 1 := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  have hdist_e₀ : dist e₀ xBar = ε * √((q : ℝ) ^ 2 + q - 1) := by
    rw [dist_eq_norm]
    have hsq : ‖e₀ - xBar‖ ^ 2 = (ε * √((q : ℝ) ^ 2 + q - 1)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hrad_nn]
      have hterm : ∀ i : Fin q,
          ‖(e₀ - xBar) i‖ ^ 2 = (if i = i₀ then 1 - 2 * ε else 0) + ε ^ 2 := fun i ↦ by
        rw [Real.norm_eq_abs, sq_abs]
        simp only [PiLp.sub_apply, e₀, PiLp.single_apply, xBar, PiLp.smul_apply, smul_eq_mul,
          allOnes_apply, mul_one, ε]
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul]
      have hqε : (q : ℝ) * ε = 1 - ε := by dsimp [ε]; field_simp [hQ_pos.ne']; ring
      calc 1 - 2 * ε + (q : ℝ) * ε ^ 2
          = 1 - 2 * ε + ((q : ℝ) * ε) * ε := by ring
        _ = 1 - 2 * ε + (1 - ε) * ε := by rw [hqε]
        _ = 1 - ε - ε ^ 2 := by ring
        _ = ε ^ 2 * ((q : ℝ) ^ 2 + (q : ℝ) - 1) := by dsimp [ε]; field_simp [hQ_pos.ne']; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hε_pos.le (Real.sqrt_nonneg _))).mp hsq
  have hdist_ge : ε * √((q : ℝ) ^ 2 + q - 1) ≤ Metric.hausdorffDist Y_inner (cppImage G g) := by
    rw [Metric.hausdorffDist_comm]
    refine le_hausdorffDist_of_mem_forall_le he₀_mem (hYinner_eq ▸ Set.singleton_nonempty xBar)
      hed_ne_top fun y hy ↦ ?_
    rw [hYinner_eq, Set.mem_singleton_iff] at hy; subst hy; exact hdist_e₀.ge
  exact ⟨hres, hYinner_eq, le_antisymm hdist_le hdist_ge⟩

end CPPDualExample

end Papers.arxiv_2103_06613
