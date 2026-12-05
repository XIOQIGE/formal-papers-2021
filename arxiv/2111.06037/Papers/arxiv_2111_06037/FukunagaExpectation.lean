module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojie Tang, "Constrained Stochastic
   Submodular Maximization with State-Dependent Costs", arXiv:2111.06037 (v1),
   https://arxiv.org/abs/2111.06037. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06037.RoundingPolicy

/-!
# Expected Utility Lower Bound for Monotone Contention Resolution Schemes

This module proves Fukunaga et al. (2019) Theorem 4 (`monotoneAlphaCRS_expectation_ge`) for
monotone lattice-submodular functions under product mixed-state distributions via the finite-product
FKG inequality (`prodTypeDist_sum_mul_ge_of_antitone`), and deduces Lemma 6 (`\label{lem:1}`,
`psiC_expectation_ge`) of `arXiv:2111.06037v1` under standard Lean axioms.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2111_06037

section FukunagaExpectation

variable {I : Type*} {B C : ℕ}

/-- **Theorem 4 of Fukunaga et al. (2019)**: For any monotone $\alpha$-CRS $\psi$ with regards to
`mixedStatePMF p x`, $\mathbb{E}_{v \sim h}[f(\psi(v))] \ge \alpha F(\bar{x})$. -/
theorem monotoneAlphaCRS_expectation_ge [Fintype I] [DecidableEq I]
    {F : Set (I → Fin (B + 1))} (p : I → PMF (Fin B))
    {f : (I → Fin (B + 1)) → ℝ} (hf_nonneg : ∀ u, 0 ≤ f u)
    (hf_mono : Monotone f) (hf_sub : TauCeti.IsSubmodular f)
    {x : I → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    {α : ℝ} {ψ : (I → Fin (B + 1)) → PMF (I → Fin (B + 1))}
    (hψ : IsMonotoneAlphaCRS F (fun i ↦ mixedCoordPMF (p i) (x i) (hx0 i) (hx1 i)) α ψ) :
    α * multilinearExtension (subsetExpectedUtility p f) x ≤
      mixedStateExpectation p x hx0 hx1
        (fun v ↦ ∑ z : I → Fin (B + 1), (ψ v z).toReal * f z) := by
  rw [isMonotoneAlphaCRS_iff, isAlphaCRS_iff] at hψ
  rcases hψ with ⟨⟨⟨hα0, hα1⟩, _, hcoord_supp, hsel⟩, hmono⟩
  rw [multilinearExtension_eq_mixedStateExpectation p f x hx0 hx1]
  let q : I → PMF (Fin (B + 1)) := fun i ↦ mixedCoordPMF (p i) (x i) (hx0 i) (hx1 i)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  let pref : ℕ → Finset I := fun m ↦ Finset.univ.filter (fun j ↦ (e j).val < m)
  have hpref0 : pref 0 = ∅ := by
    ext j; simp [pref]
  have hprefn : pref n = Finset.univ := by
    ext j; simp [pref]
  have hpref_succ : ∀ k : Fin n,
      pref (k.val + 1) = insert (e.symm k) (pref k.val) ∧ e.symm k ∉ pref k.val := by
    intro k
    refine ⟨?_, ?_⟩
    · ext j
      simp only [pref, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact Or.inr hlt
        · left
          apply e.injective
          ext
          simpa using heq
      · rintro (rfl | hlt)
        · simp
        · omega
    · simp [pref]
  let restrictVec : (I → Fin (B + 1)) → Finset I → (I → Fin (B + 1)) :=
    fun w S j ↦ if j ∈ S then w j else 0
  have hrestrict_mono : ∀ S : Finset I, Monotone (fun w ↦ restrictVec w S) := by
    intro S w₁ w₂ hw j
    dsimp only [restrictVec]
    split_ifs
    · exact hw j
    · exact le_rfl
  have htel : ∀ w : I → Fin (B + 1),
      f w - f 0 = ∑ k : Fin n,
        (f (restrictVec w (pref (k.val + 1))) - f (restrictVec w (pref k.val))) := by
    intro w
    rw [Fin.sum_univ_eq_sum_range
      (fun m ↦ f (restrictVec w (pref (m + 1))) - f (restrictVec w (pref m))) n,
      Finset.sum_range_sub (fun m ↦ f (restrictVec w (pref m))) n]
    have h0 : restrictVec w (pref 0) = 0 := by ext j; simp [restrictVec, hpref0]
    have hn : restrictVec w (pref n) = w := by ext j; simp [restrictVec, hprefn]
    rw [h0, hn]
  have hdr := isDRSubmodular_iff.mp (isDRSubmodular_of_mono_isSubmodular hf_mono hf_sub)
  have hstep : ∀ k : Fin n,
      α * mixedStateExpectation p x hx0 hx1
        (fun v ↦ f (restrictVec v (pref (k.val + 1))) - f (restrictVec v (pref k.val))) ≤
      mixedStateExpectation p x hx0 hx1
        (fun v ↦ ∑ z : I → Fin (B + 1), (ψ v z).toReal *
          (f (restrictVec z (pref (k.val + 1))) - f (restrictVec z (pref k.val)))) := by
    intro k
    let ik : I := e.symm k
    obtain ⟨hins, hnotmem⟩ := hpref_succ k
    let g : Fin B → (I → Fin (B + 1)) → ℝ := fun s v ↦
      f (restrictVec v (pref k.val) ⊔ unitExtVec ik s.succ) - f (restrictVec v (pref k.val))
    have hg_nonneg : ∀ s v, 0 ≤ g s v :=
      fun s v ↦ sub_nonneg.mpr (hf_mono le_sup_left)
    have hg_anti : ∀ s, Antitone (g s) := fun s v₁ v₂ hv ↦
      hdr (hrestrict_mono (pref k.val) hv) ik s.succ
    have hpoint : ∀ v : I → Fin (B + 1),
        (∑ s : Fin B, (if v ik = s.succ then alphaCRSCoordProb ψ v ik * g s v else 0)) ≤
          ∑ z : I → Fin (B + 1), (ψ v z).toReal *
            (f (restrictVec z (pref (k.val + 1))) - f (restrictVec z (pref k.val))) := by
      intro v
      by_cases hvik : v ik = 0
      · have hzero : (∑ s : Fin B,
            if v ik = s.succ then alphaCRSCoordProb ψ v ik * g s v else 0) = 0 :=
          Finset.sum_eq_zero fun s _ ↦ by
            have hne : v ik ≠ s.succ := by rw [hvik]; exact (Fin.succ_ne_zero s).symm
            simp [hne]
        rw [hzero]
        refine Finset.sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
        refine sub_nonneg.mpr (hf_mono fun j ↦ ?_)
        dsimp only [restrictVec]
        split_ifs with h₁ h₂
        · exact le_rfl
        · exfalso; apply h₂; rw [hins]; exact Finset.mem_insert_of_mem h₁
        · exact Fin.zero_le _
        · exact le_rfl
      · obtain ⟨s₀, hs₀⟩ := Fin.exists_succ_eq_of_ne_zero hvik
        rw [Finset.sum_eq_single s₀]
        · simp only [← hs₀, ↓reduceIte, alphaCRSCoordProb_def, Finset.sum_mul]
          refine Finset.sum_le_sum fun z _ ↦ ?_
          by_cases hz_supp : z ∈ (ψ v).support
          · by_cases hzik : z ik = v ik
            · simp only [hzik, ← hs₀, ↓reduceIte]
              have hz_le_v : restrictVec z (pref k.val) ≤ restrictVec v (pref k.val) := by
                intro j
                dsimp only [restrictVec]
                split_ifs
                · rcases hcoord_supp v z hz_supp j with h0 | hv
                  · rw [h0]; exact Fin.zero_le _
                  · exact le_of_eq hv
                · exact le_rfl
              have hsup_eq : restrictVec z (pref (k.val + 1)) =
                  restrictVec z (pref k.val) ⊔ unitExtVec ik s₀.succ := by
                ext j
                rw [hins]
                dsimp only [restrictVec, Pi.sup_apply]
                by_cases hj : j = ik
                · subst hj
                  simp [ik, hnotmem, hzik, ← hs₀]
                · simp [ik, hj]
              rw [hsup_eq]
              exact mul_le_mul_of_nonneg_left (hdr hz_le_v ik s₀.succ) ENNReal.toReal_nonneg
            · have hne : z ik ≠ s₀.succ := by rw [hs₀]; exact hzik
              simp only [hne, ↓reduceIte, zero_mul]
              refine mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hf_mono fun j ↦ ?_))
              dsimp only [restrictVec]
              split_ifs with h₁ h₂
              · exact le_rfl
              · exfalso; apply h₂; rw [hins]; exact Finset.mem_insert_of_mem h₁
              · exact Fin.zero_le _
              · exact le_rfl
          · rw [PMF.mem_support_iff, not_not] at hz_supp
            simp [hz_supp]
        · intro s _ hsne
          have hne : v ik ≠ s.succ := by
            rw [← hs₀]
            exact fun h ↦ hsne (Fin.succ_inj.mp h).symm
          simp [hne]
        · simp
    have hslice : ∀ s : Fin B,
        α * (∑ v : I → Fin (B + 1), (mixedStatePMF p x hx0 hx1 v).toReal *
          (if v ik = s.succ then g s v else 0)) ≤
        ∑ v : I → Fin (B + 1), (mixedStatePMF p x hx0 hx1 v).toReal *
          (if v ik = s.succ then alphaCRSCoordProb ψ v ik * g s v else 0) := by
      intro s
      have hrew : ∀ h : (I → Fin (B + 1)) → ℝ,
          (∑ v : I → Fin (B + 1), (mixedStatePMF p x hx0 hx1 v).toReal *
            (if v ik = s.succ then h v else 0)) =
          (q ik s.succ).toReal *
            ∑ vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) ik,
              ProbabilityTheory.otherTypeDist (fun j a ↦ (q j a).toReal) ik vo *
                h (ProbabilityTheory.extendProfile ik s.succ vo) := by
        intro h
        rw [ProbabilityTheory.sum_typeProfile_eq_sum_otherTypes
          (Θ := fun _ : I ↦ Fin (B + 1)) ik, Finset.sum_eq_single s.succ]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun vo _ ↦ ?_
          rw [toReal_mixedStatePMF_apply]
          have hfac := ProbabilityTheory.prodTypeDist_extendProfile
            (fun j a ↦ (q j a).toReal) ik s.succ vo
          rw [ProbabilityTheory.prodTypeDist_apply] at hfac
          change (∏ i, ((q i) (ProbabilityTheory.extendProfile ik s.succ vo i)).toReal) * _ = _
          rw [hfac]
          simp [mul_assoc]
        · intro a _ ha
          exact Finset.sum_eq_zero fun vo _ ↦ by simp [ha]
        · simp
      rw [hrew (g s), hrew (fun v ↦ alphaCRSCoordProb ψ v ik * g s v),
        ← mul_assoc, mul_comm α, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      let f₁ : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) ik → ℝ :=
        fun vo ↦ alphaCRSCoordProb ψ (ProbabilityTheory.extendProfile ik s.succ vo) ik
      let f₂ : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) ik → ℝ :=
        fun vo ↦ g s (ProbabilityTheory.extendProfile ik s.succ vo)
      have hext_mono : Monotone
          (fun vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) ik ↦
            ProbabilityTheory.extendProfile ik s.succ vo) := by
        intro vo₁ vo₂ hvo j
        rcases eq_or_ne j ik with rfl | hj
        · simp
        · simp [hj, hvo ⟨j, hj⟩]
      have hf₁_anti : Antitone f₁ := fun vo₁ vo₂ hvo ↦
        hmono (hext_mono hvo) ik (by simp)
      have hf₂_anti : Antitone f₂ := (hg_anti s).comp_monotone hext_mono
      have hfkg := prodTypeDist_sum_mul_ge_of_antitone
        (fun j ↦ (q j.1).isProbDist_toProbDist) hf₁_anti hf₂_anti
      have hother : ∀ vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) ik,
          ProbabilityTheory.otherTypeDist (fun j a ↦ (q j a).toReal) ik vo =
            ProbabilityTheory.prodTypeDist (fun j : {j : I // j ≠ ik} ↦ fun a ↦ (q j.1 a).toReal)
              vo := fun _ ↦ rfl
      simp_rw [hother]
      have hsel_s : α ≤ ∑ vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) ik,
          ProbabilityTheory.prodTypeDist (fun j : {j : I // j ≠ ik} ↦ fun a ↦ (q j.1 a).toReal)
            vo * f₁ vo := by
        simpa [alphaCRSCondSelectProb_def, f₁, hother] using hsel ik s.succ (Fin.succ_ne_zero s)
      have hf₂_nn : 0 ≤ ∑ vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) ik,
          ProbabilityTheory.prodTypeDist (fun j : {j : I // j ≠ ik} ↦ fun a ↦ (q j.1 a).toReal)
            vo * f₂ vo :=
        Finset.sum_nonneg fun vo _ ↦ mul_nonneg
          (ProbabilityTheory.prodTypeDist_nonneg (fun j _ ↦ ENNReal.toReal_nonneg) vo)
          (hg_nonneg s _)
      exact (mul_le_mul_of_nonneg_right hsel_s hf₂_nn).trans hfkg
    have hsum_s : (∑ s : Fin B, ∑ v : I → Fin (B + 1),
        (mixedStatePMF p x hx0 hx1 v).toReal * (if v ik = s.succ then g s v else 0)) =
        mixedStateExpectation p x hx0 hx1
          (fun v ↦ f (restrictVec v (pref (k.val + 1))) - f (restrictVec v (pref k.val))) := by
      rw [Finset.sum_comm, mixedStateExpectation_def]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      by_cases hvik : v ik = 0
      · have h0 : (∑ s : Fin B, if v ik = s.succ then g s v else 0) = 0 :=
          Finset.sum_eq_zero fun s _ ↦ by
            have hne : v ik ≠ s.succ := by rw [hvik]; exact (Fin.succ_ne_zero s).symm
            simp [hne]
        have hvec0 : restrictVec v (pref (k.val + 1)) = restrictVec v (pref k.val) := by
          ext j
          rw [hins]
          dsimp only [restrictVec]
          by_cases hj : j = ik
          · subst hj
            simp [ik, hnotmem, hvik]
          · have hj' : j ≠ e.symm k := hj
            simp [hj']
        rw [h0, hvec0, sub_self]
      · obtain ⟨s₀, hs₀⟩ := Fin.exists_succ_eq_of_ne_zero hvik
        rw [Finset.sum_eq_single s₀]
        · simp only [← hs₀, ↓reduceIte, g]
          have hvec_sup : restrictVec v (pref (k.val + 1)) =
              restrictVec v (pref k.val) ⊔ unitExtVec ik s₀.succ := by
            ext j
            rw [hins]
            dsimp only [restrictVec, Pi.sup_apply]
            by_cases hj : j = ik
            · subst hj
              simp [ik, hnotmem, ← hs₀]
            · simp [ik, hj]
          rw [hvec_sup]
        · intro s _ hsne
          have hne : v ik ≠ s.succ := by
            rw [← hs₀]
            exact fun h ↦ hsne (Fin.succ_inj.mp h).symm
          simp [hne]
        · simp
    calc α * mixedStateExpectation p x hx0 hx1
          (fun v ↦ f (restrictVec v (pref (k.val + 1))) - f (restrictVec v (pref k.val)))
        = ∑ s : Fin B, α * ∑ v : I → Fin (B + 1),
            (mixedStatePMF p x hx0 hx1 v).toReal * (if v ik = s.succ then g s v else 0) := by
          rw [← hsum_s, Finset.mul_sum]
      _ ≤ ∑ s : Fin B, ∑ v : I → Fin (B + 1),
            (mixedStatePMF p x hx0 hx1 v).toReal *
              (if v ik = s.succ then alphaCRSCoordProb ψ v ik * g s v else 0) :=
          Finset.sum_le_sum fun s _ ↦ hslice s
      _ = ∑ v : I → Fin (B + 1), (mixedStatePMF p x hx0 hx1 v).toReal *
            (∑ s : Fin B, if v ik = s.succ then alphaCRSCoordProb ψ v ik * g s v else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ ↦ by rw [← Finset.mul_sum]
      _ ≤ mixedStateExpectation p x hx0 hx1
            (fun v ↦ ∑ z : I → Fin (B + 1), (ψ v z).toReal *
              (f (restrictVec z (pref (k.val + 1))) - f (restrictVec z (pref k.val)))) := by
          rw [← mixedStateExpectation_def]
          exact mixedStateExpectation_mono p x hx0 hx1 hpoint
  have hsum_all : α * (mixedStateExpectation p x hx0 hx1 f - f 0) ≤
      mixedStateExpectation p x hx0 hx1
        (fun v ↦ ∑ z : I → Fin (B + 1), (ψ v z).toReal * f z) - f 0 := by
    have h1 : mixedStateExpectation p x hx0 hx1 f - f 0 =
        ∑ k : Fin n, mixedStateExpectation p x hx0 hx1
          (fun v ↦ f (restrictVec v (pref (k.val + 1))) - f (restrictVec v (pref k.val))) := by
      rw [← mixedStateExpectation_const p x hx0 hx1 (f 0), mixedStateExpectation_def,
        mixedStateExpectation_def, ← Finset.sum_sub_distrib]
      simp_rw [← mul_sub, htel, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [mixedStateExpectation_def]
    have h2 : mixedStateExpectation p x hx0 hx1
        (fun v ↦ ∑ z : I → Fin (B + 1), (ψ v z).toReal * f z) - f 0 =
        ∑ k : Fin n, mixedStateExpectation p x hx0 hx1
          (fun v ↦ ∑ z : I → Fin (B + 1), (ψ v z).toReal *
            (f (restrictVec z (pref (k.val + 1))) - f (restrictVec z (pref k.val)))) := by
      rw [← mixedStateExpectation_const p x hx0 hx1 (f 0), mixedStateExpectation_def,
        mixedStateExpectation_def, ← Finset.sum_sub_distrib]
      have hterm : ∀ v : I → Fin (B + 1),
          (mixedStatePMF p x hx0 hx1 v).toReal *
              (∑ z : I → Fin (B + 1), (ψ v z).toReal * f z) -
            (mixedStatePMF p x hx0 hx1 v).toReal * f 0 =
          ∑ k : Fin n, (mixedStatePMF p x hx0 hx1 v).toReal *
            (∑ z : I → Fin (B + 1), (ψ v z).toReal *
              (f (restrictVec z (pref (k.val + 1))) - f (restrictVec z (pref k.val)))) := by
        intro v
        have hψ1 : (∑ z : I → Fin (B + 1), (ψ v z).toReal) = 1 :=
          (ψ v).isProbDist_toProbDist.sum_eq_one
        have hd : (∑ z : I → Fin (B + 1), (ψ v z).toReal * f z) - f 0 =
            ∑ k : Fin n, ∑ z : I → Fin (B + 1), (ψ v z).toReal *
              (f (restrictVec z (pref (k.val + 1))) - f (restrictVec z (pref k.val))) := by
          calc (∑ z : I → Fin (B + 1), (ψ v z).toReal * f z) - f 0
              = ∑ z : I → Fin (B + 1), (ψ v z).toReal * (f z - f 0) := by
                simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hψ1, one_mul]
            _ = ∑ z : I → Fin (B + 1), ∑ k : Fin n, (ψ v z).toReal *
                  (f (restrictVec z (pref (k.val + 1))) - f (restrictVec z (pref k.val))) := by
                refine Finset.sum_congr rfl fun z _ ↦ by rw [htel, Finset.mul_sum]
            _ = _ := Finset.sum_comm
        rw [← mul_sub, hd, Finset.mul_sum]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [mixedStateExpectation_def]
    rw [h1, h2, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ hstep k
  have hf0 : 0 ≤ (1 - α) * f 0 := mul_nonneg (sub_nonneg.mpr hα1) (hf_nonneg 0)
  linarith

/-- **Lemma 6**: Under the hypotheses of Lemma 5,
$\mathbb{E}_{v \sim h}[f(\psi^c(v))] \ge (1 - \min\{2\beta, 1/2\})\gamma F(\bar{y})$. -/
theorem psiC_expectation_ge [Fintype I] [DecidableEq I]
    {outerFamily : Set (Finset I)} (hOuter : IsLowerSet outerFamily)
    (p : I → PMF (Fin B)) {f : (I → Fin (B + 1)) → ℝ}
    (hf_nonneg : ∀ u, 0 ≤ f u) (hf_mono : Monotone f) (hf_sub : TauCeti.IsSubmodular f)
    (c : I → Fin B → ℕ) (hc : ∀ i, Monotone (c i))
    {β γ : ℝ} (hβ : 0 ≤ β)
    {y : I → Fin (C + 1) → ℝ}
    (hy : IsScaledP1Feasible outerFamily p c C (min β (1 / 4)) y)
    (hy0 : ∀ i t, 0 ≤ y i t) (hy_marg1 : ∀ i, scheduleMarginal y i ≤ 1)
    {χ : Finset I → PMF (Finset I)}
    (hχ : IsMonotoneBalancedCRS outerFamily (scheduleMarginal y)
      (scheduleMarginal_nonneg hy0) hy_marg1 γ χ) :
    ((1 - min (2 * β) (1 / 2)) * γ) *
        multilinearExtension (subsetExpectedUtility p f) (scheduleMarginal y) ≤
      mixedStateExpectation p (scheduleMarginal y)
        (scheduleMarginal_nonneg hy0) hy_marg1
        (fun v ↦ ∑ z : I → Fin (B + 1), (psiC χ c y hy0 v z).toReal * f z) :=
  monotoneAlphaCRS_expectation_ge p hf_nonneg hf_mono hf_sub
    (scheduleMarginal_nonneg hy0) hy_marg1
    (psiC_isMonotoneAlphaCRS hOuter p c hc hβ hy hy0 hy_marg1 hχ)

end FukunagaExpectation

end Papers.arxiv_2111_06037
