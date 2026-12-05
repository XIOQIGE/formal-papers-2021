module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Rosen, Adnan M. Abu-Mahfouz, Ling
   Cheng, "A Note on Slepian-Wolf Bounds for Several Node Grouping Configurations",
   arXiv:2104.09925 (v1), https://arxiv.org/abs/2104.09925. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_09925.CombinedGrouping

/-!
# Connected Five-Node Witness for Combined Regular and Markov Grouping

Concrete five-node connected witness (`N = 5`, `k = 2`, `r = 1`) for Theorem 2
(``) in Section IV (``) of Rosen, Abu-Mahfouz, and Cheng
(`arXiv:2104.09925v1`): every consecutive pair of sources `(X i, X (i + 1))` is genuinely
correlated (`¬ IndepFun`), while `IsCombinedRegularMarkov X P 2 1` holds and the global Markov
property `IsDiscreteMarkovChain X P` fails.

## Main declarations

- `Papers.arxiv_2104_09925.exists_nontrivial_combinedRegularMarkov_witness`.

## Source correspondence

In `bounds_paper.tex` (`arXiv:2104.09925v1`), Section IV
(``), Theorem 2 (``):
- Non-vacuity and genuine-correlation witness with global Markov failure:
  `exists_nontrivial_combinedRegularMarkov_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability

namespace Papers.arxiv_2104_09925

private lemma condMutualInfoRVReal_eq_zero_of_indepFun_factors {Ω α β γ δ ε : Type*}
    [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    [MeasurableSpace δ] [MeasurableSpace ε]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → δ} {Z : Ω → ε} (hW : Measurable W) (hZ : Measurable Z) (hWZ : IndepFun W Z P)
    {f : γ → ε → α} {g : δ → β} {h : δ → γ}
    (hf : ∀ u, Measurable (f u)) (hg : Measurable g) (hh : Measurable h) :
    condMutualInfoRVReal (fun ω ↦ f (h (W ω)) (Z ω)) (g ∘ W) (h ∘ W) P = 0 := by
  let T : Ω → α := fun ω ↦ f (h (W ω)) (Z ω)
  let V : Ω → β := g ∘ W
  let U : Ω → γ := h ∘ W
  have hU : Measurable U := hh.comp hW
  have hV : Measurable V := hg.comp hW
  have hT : Measurable T := by
    have hf_unc : Measurable (Function.uncurry f) :=
      measurable_from_prod_countable_right fun u ↦ hf u
    exact hf_unc.comp (hU.prodMk hZ)
  rw [condMutualInfoRVReal_eq_zero_iff hT.aemeasurable hV.aemeasurable hU.aemeasurable]
  intro a v u
  let SZ : Set ε := {z | f u z = a}
  let SW : Set δ := {w | g w = v ∧ h w = u}
  let SU : Set δ := {w | h w = u}
  have hSZ : MeasurableSet SZ := (hf u) (measurableSet_singleton a)
  have hSW : MeasurableSet SW :=
    (hg (measurableSet_singleton v)).inter (hh (measurableSet_singleton u))
  have hSU : MeasurableSet SU := hh (measurableSet_singleton u)
  have hs_abc : T ⁻¹' {a} ∩ (V ⁻¹' {v} ∩ U ⁻¹' {u}) = Z ⁻¹' SZ ∩ W ⁻¹' SW := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      T, V, U, SZ, SW, Function.comp_apply]
    constructor
    · rintro ⟨hTω, hVω, hUω⟩
      rw [hUω] at hTω
      exact ⟨hTω, hVω, hUω⟩
    · rintro ⟨hZω, hVω, hUω⟩
      rw [← hUω] at hZω
      exact ⟨hZω, hVω, hUω⟩
  have hs_ac : T ⁻¹' {a} ∩ U ⁻¹' {u} = Z ⁻¹' SZ ∩ W ⁻¹' SU := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      T, U, SZ, SU, Function.comp_apply]
    constructor
    · rintro ⟨hTω, hUω⟩
      rw [hUω] at hTω
      exact ⟨hTω, hUω⟩
    · rintro ⟨hZω, hUω⟩
      rw [← hUω] at hZω
      exact ⟨hZω, hUω⟩
  have hs_bc : V ⁻¹' {v} ∩ U ⁻¹' {u} = W ⁻¹' SW := by
    ext ω
    simp [V, U, SW]
  have hs_c : U ⁻¹' {u} = W ⁻¹' SU := by
    ext ω
    simp [U, SU]
  have hindZW : IndepFun Z W P := hWZ.symm
  have hm1 : P.real (Z ⁻¹' SZ ∩ W ⁻¹' SW) = P.real (Z ⁻¹' SZ) * P.real (W ⁻¹' SW) := by
    have := congrArg ENNReal.toReal (hindZW.measure_inter_preimage_eq_mul SZ SW hSZ hSW)
    simpa [Measure.real, ENNReal.toReal_mul] using this
  have hm2 : P.real (Z ⁻¹' SZ ∩ W ⁻¹' SU) = P.real (Z ⁻¹' SZ) * P.real (W ⁻¹' SU) := by
    have := congrArg ENNReal.toReal (hindZW.measure_inter_preimage_eq_mul SZ SU hSZ hSU)
    simpa [Measure.real, ENNReal.toReal_mul] using this
  rw [hs_abc, hs_ac, hs_bc, hs_c, hm1, hm2]
  ring

private lemma blockCondIndep_of_factors_indep {Ω I : Type*} [MeasurableSpace Ω]
    {α : I → Type*} [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] {X : ∀ i : I, Ω → α i} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i)) (A B C : Finset I)
    {δ ε : Type*} [MeasurableSpace δ] [MeasurableSpace ε]
    {W : Ω → δ} {Z : Ω → ε} (hW : Measurable W) (hZ : Measurable Z) (hWZ : IndepFun W Z P)
    {f : (∀ k : ↥C, α k.1) → ε → (∀ i : ↥A, α i.1)}
    {g : δ → (∀ j : ↥B, α j.1)} {h : δ → (∀ k : ↥C, α k.1)}
    (hf : ∀ u, Measurable (f u)) (hg : Measurable g) (hh : Measurable h)
    (hA_eq : coordBlock X A = fun ω ↦ f (coordBlock X C ω) (Z ω))
    (hB_eq : coordBlock X B = g ∘ W) (hC_eq : coordBlock X C = h ∘ W) :
    blockCondIndep X P (A : Set I) (B : Set I) (C : Set I) := by
  classical
  let _ := fun i ↦ Fintype.ofFinite (α i)
  have hA : Measurable (coordBlock X A) := measurable_coordBlock hX A
  have hB : Measurable (coordBlock X B) := measurable_coordBlock hX B
  have hC : Measurable (coordBlock X C) := measurable_coordBlock hX C
  have hcmi : condMutualInfoRVReal (coordBlock X A) (coordBlock X B) (coordBlock X C) P = 0 := by
    rw [hA_eq, hB_eq, hC_eq]
    dsimp only [Function.comp_apply]
    exact condMutualInfoRVReal_eq_zero_of_indepFun_factors hW hZ hWZ hf hg hh
  rw [condMutualInfoRVReal_eq_cond_sub hA.aemeasurable hB.aemeasurable hC.aemeasurable,
    sub_eq_zero] at hcmi
  have hcoe : ∀ S : Finset I,
      blockSigma X (S : Set I) = MeasurableSpace.comap (coordBlock X S) inferInstance :=
    fun S ↦ blockSigma_coe_eq_comap_finset_restrict X S
  rw [blockCondIndep_iff, hcoe A, hcoe B, hcoe C,
    ← condEntropyRVReal_prod_right_eq_iff_subsigmaCondIndep hA hB hC]
  exact hcmi.symm

private lemma pi_uniform_bool_five_measureReal (p : (Fin 5 → Bool) → Bool) :
    (Measure.pi fun _ : Fin 5 ↦ (PMF.uniformFintype Bool).toMeasure).real {ω | p ω = true} =
      ((Finset.univ.filter fun ω : Fin 5 → Bool ↦ p ω = true).card : ℝ) / 32 := by
  let P : Measure (Fin 5 → Bool) :=
    Measure.pi fun _ : Fin 5 ↦ (PMF.uniformFintype Bool).toMeasure
  have hsing : ∀ ω : Fin 5 → Bool, P {ω} = (32 : ℝ≥0∞)⁻¹ := fun ω ↦ by
    have hpi :
        ({ω} : Set (Fin 5 → Bool)) = Set.univ.pi fun i : Fin 5 ↦ ({ω i} : Set Bool) := by
      ext y; simp [funext_iff]
    rw [hpi, Measure.pi_pi]
    have hterm : ∀ i : Fin 5, (PMF.uniformFintype Bool).toMeasure {ω i} = (2 : ℝ≥0∞)⁻¹ :=
      fun i ↦ by
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformFintype_apply,
          Fintype.card_bool]
        norm_num
    simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.inv_pow]
    norm_num
  let s : Finset (Fin 5 → Bool) := Finset.univ.filter fun ω ↦ p ω = true
  have hs :
      ({ω : Fin 5 → Bool | p ω = true} : Set (Fin 5 → Bool)) = (s : Set (Fin 5 → Bool)) := by
    ext ω; simp [s]
  rw [Measure.real, hs, ← sum_measure_singleton,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top P _)]
  simp_rw [hsing, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

private def singletonCoordEquivCombined {n : ℕ} (k : Fin n) :
    (∀ _ : ({k} : Finset (Fin n)), Bool) ≃ᵐ Bool where
  toEquiv :=
    { toFun := fun f ↦ f ⟨k, Finset.mem_singleton_self k⟩
      invFun := fun b _ ↦ b
      left_inv := fun f ↦ by ext ⟨r, hr⟩; obtain rfl := Finset.mem_singleton.mp hr; rfl
      right_inv := fun _ ↦ rfl }
  measurable_toFun := Measurable.of_discrete
  measurable_invFun := Measurable.of_discrete

private lemma not_indepFun_bool_five {U V : (Fin 5 → Bool) → Bool}
    (pU pV : (Fin 5 → Bool) → Bool)
    (hU : U ⁻¹' ({true} : Set Bool) = {ω | pU ω = true})
    (hV : V ⁻¹' ({true} : Set Bool) = {ω | pV ω = true})
    (hcard : (Finset.univ.filter fun ω : Fin 5 → Bool ↦ (pU ω && pV ω) = true).card * 32 ≠
      (Finset.univ.filter fun ω : Fin 5 → Bool ↦ pU ω = true).card *
        (Finset.univ.filter fun ω : Fin 5 → Bool ↦ pV ω = true).card) :
    ¬ IndepFun U V (Measure.pi fun _ : Fin 5 ↦ (PMF.uniformFintype Bool).toMeasure) := by
  intro hind
  have hinter := hind.measure_inter_preimage_eq_mul
    {true} {true} (measurableSet_singleton true) (measurableSet_singleton true)
  have hreal := congrArg ENNReal.toReal hinter
  rw [ENNReal.toReal_mul] at hreal
  have hUV : U ⁻¹' ({true} : Set Bool) ∩ V ⁻¹' ({true} : Set Bool) =
      {ω | (pU ω && pV ω) = true} := by
    ext ω
    have h1 : U ω = true ↔ pU ω = true := by simpa using Set.ext_iff.mp hU ω
    have h2 : V ω = true ↔ pV ω = true := by simpa using Set.ext_iff.mp hV ω
    simp [h1, h2]
  change (Measure.pi fun _ : Fin 5 ↦ (PMF.uniformFintype Bool).toMeasure).real
    (U ⁻¹' {true} ∩ V ⁻¹' {true}) =
    (Measure.pi fun _ : Fin 5 ↦ (PMF.uniformFintype Bool).toMeasure).real (U ⁻¹' {true}) *
    (Measure.pi fun _ : Fin 5 ↦ (PMF.uniformFintype Bool).toMeasure).real (V ⁻¹' {true}) at hreal
  rw [hUV, hU, hV, pi_uniform_bool_five_measureReal, pi_uniform_bool_five_measureReal,
    pi_uniform_bool_five_measureReal] at hreal
  have hnat :
      ((Finset.univ.filter fun ω : Fin 5 → Bool ↦ (pU ω && pV ω) = true).card * 32 : ℝ) =
        (Finset.univ.filter fun ω : Fin 5 → Bool ↦ pU ω = true).card *
          (Finset.univ.filter fun ω : Fin 5 → Bool ↦ pV ω = true).card := by
    linarith
  exact hcard (by exact_mod_cast hnat)

/-- Concrete 5-node connected witness (`N = 5`, `k = 2`, `r = 1`) satisfying
`IsCombinedRegularMarkov X P 2 1` where every consecutive pair of sources `(X i, X (i + 1))`
is genuinely correlated (`¬ IndepFun`), while failing the global Markov property. -/
theorem exists_nontrivial_combinedRegularMarkov_witness :
    ∃ (P : Measure (Fin 5 → Bool)) (X : Fin 5 → (Fin 5 → Bool) → Bool),
      IsProbabilityMeasure P ∧ (∀ i, Measurable (X i)) ∧
        IsCombinedRegularMarkov X P 2 1 ∧
        ¬ IndepFun (X 0) (X 1) P ∧
        ¬ IndepFun (X 1) (X 2) P ∧
        ¬ IndepFun (X 2) (X 3) P ∧
        ¬ IndepFun (X 3) (X 4) P ∧
        ¬ IsDiscreteMarkovChain X P := by
  let P : Measure (Fin 5 → Bool) :=
    Measure.pi fun _ : Fin 5 ↦ (PMF.uniformFintype Bool).toMeasure
  let X : Fin 5 → (Fin 5 → Bool) → Bool := fun i ω ↦ match i with
    | ⟨0, _⟩ => ω 0
    | ⟨1, _⟩ => ω 0 && ω 1
    | ⟨2, _⟩ => (ω 0 && ω 1) && ω 2
    | ⟨3, _⟩ => ((ω 0 && ω 1) && ω 2) && ω 3
    | ⟨4, _⟩ => ((ω 0 && ω 1) && ω 2) && ω 4
  have hX : ∀ i, Measurable (X i) := fun _ ↦ Measurable.of_discrete
  have hindZ : iIndepFun (fun (i : Fin 5) (ω : Fin 5 → Bool) ↦ ω i) P :=
    iIndepFun_pi fun _ ↦ (measurable_id : Measurable (fun b : Bool ↦ b)).aemeasurable
  refine ⟨P, X, inferInstance, hX, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isCombinedRegularMarkov_iff]
    intro m hm1 hm2 hm5
    have hm_cases : m = 1 ∨ m = 2 := by omega
    rcases hm_cases with rfl | rfl
    · let A1 : Finset (Fin 5) := Finset.univ.filter fun i : Fin 5 ↦ 1 < i.val
      let B1 : Finset (Fin 5) := Finset.univ.filter fun j : Fin 5 ↦ j.val < 1
      let C1 : Finset (Fin 5) := {⟨1, hm5⟩}
      let S1 : Finset (Fin 5) := {0, 1}
      let T1 : Finset (Fin 5) := {2, 3, 4}
      have hdisj1 : Disjoint (S1 : Set (Fin 5)) (T1 : Set (Fin 5)) := by
        rw [Finset.disjoint_coe]; decide
      let W1 : (Fin 5 → Bool) → (∀ _ : (S1 : Set (Fin 5)), Bool) := fun ω r ↦ ω r.1
      let Z1 : (Fin 5 → Bool) → (∀ _ : (T1 : Set (Fin 5)), Bool) := fun ω r ↦ ω r.1
      have hW1Z1 : IndepFun W1 Z1 P := hindZ.indepFun_set _ _ hdisj1 fun _ ↦ measurable_pi_apply _
      let f1 : (∀ _ : ↥C1, Bool) → (∀ _ : (T1 : Set (Fin 5)), Bool) → (∀ _ : ↥A1, Bool) :=
        fun c z i ↦
          let c1 := c ⟨⟨1, hm5⟩, Finset.mem_singleton_self _⟩
          match i with
          | ⟨⟨2, _⟩, _⟩ => c1 && z ⟨2, by simp [T1]⟩
          | ⟨⟨3, _⟩, _⟩ => (c1 && z ⟨2, by simp [T1]⟩) && z ⟨3, by simp [T1]⟩
          | ⟨⟨4, _⟩, _⟩ => (c1 && z ⟨2, by simp [T1]⟩) && z ⟨4, by simp [T1]⟩
          | ⟨⟨0, _⟩, hi⟩ => False.elim (by dsimp at hi; revert hi; decide)
          | ⟨⟨1, _⟩, hi⟩ => False.elim (by dsimp at hi; revert hi; decide)
      let g1 : (∀ _ : (S1 : Set (Fin 5)), Bool) → (∀ _ : ↥B1, Bool) :=
        fun w _ ↦ w ⟨0, by simp [S1]⟩
      let h1 : (∀ _ : (S1 : Set (Fin 5)), Bool) → (∀ _ : ↥C1, Bool) :=
        fun w _ ↦ w ⟨0, by simp [S1]⟩ && w ⟨1, by simp [S1]⟩
      have hA1 : coordBlock X A1 = fun ω ↦ f1 (coordBlock X C1 ω) (Z1 ω) := by
        funext ω; ext ⟨i, hi⟩
        have hi1 : 1 < i.val := (Finset.mem_filter.mp hi).2
        fin_cases i <;> simp_all [coordBlock_apply, f1, Z1, X]
      have hB1 : coordBlock X B1 = g1 ∘ W1 := by
        funext ω; ext ⟨j, hj⟩
        have hj1 : j.val < 1 := (Finset.mem_filter.mp hj).2
        fin_cases j <;> simp_all [coordBlock_apply, g1, W1, X]
      have hC1 : coordBlock X C1 = h1 ∘ W1 := by
        funext ω; ext ⟨k, hk⟩
        have hk1 : k = ⟨1, hm5⟩ := Finset.mem_singleton.mp hk
        subst hk1
        simp [coordBlock_apply, h1, W1, X]
      have hBCI := blockCondIndep_of_factors_indep hX A1 B1 C1 Measurable.of_discrete
        Measurable.of_discrete hW1Z1 (fun _ ↦ Measurable.of_discrete) Measurable.of_discrete
        Measurable.of_discrete hA1 hB1 hC1
      simpa [A1, B1, C1] using hBCI
    · let A2 : Finset (Fin 5) := Finset.univ.filter fun i : Fin 5 ↦ 2 < i.val
      let B2 : Finset (Fin 5) := Finset.univ.filter fun j : Fin 5 ↦ j.val < 2
      let C2 : Finset (Fin 5) := {⟨2, hm5⟩}
      let S2 : Finset (Fin 5) := {0, 1, 2}
      let T2 : Finset (Fin 5) := {3, 4}
      have hdisj2 : Disjoint (S2 : Set (Fin 5)) (T2 : Set (Fin 5)) := by
        rw [Finset.disjoint_coe]; decide
      let W2 : (Fin 5 → Bool) → (∀ _ : (S2 : Set (Fin 5)), Bool) := fun ω r ↦ ω r.1
      let Z2 : (Fin 5 → Bool) → (∀ _ : (T2 : Set (Fin 5)), Bool) := fun ω r ↦ ω r.1
      have hW2Z2 : IndepFun W2 Z2 P := hindZ.indepFun_set _ _ hdisj2 fun _ ↦ measurable_pi_apply _
      let f2 : (∀ _ : ↥C2, Bool) → (∀ _ : (T2 : Set (Fin 5)), Bool) → (∀ _ : ↥A2, Bool) :=
        fun c z i ↦
          let c2 := c ⟨⟨2, hm5⟩, Finset.mem_singleton_self _⟩
          match i with
          | ⟨⟨3, _⟩, _⟩ => c2 && z ⟨3, by simp [T2]⟩
          | ⟨⟨4, _⟩, _⟩ => c2 && z ⟨4, by simp [T2]⟩
          | ⟨⟨0, _⟩, hi⟩ => False.elim (by dsimp at hi; revert hi; decide)
          | ⟨⟨1, _⟩, hi⟩ => False.elim (by dsimp at hi; revert hi; decide)
          | ⟨⟨2, _⟩, hi⟩ => False.elim (by dsimp at hi; revert hi; decide)
      let g2 : (∀ _ : (S2 : Set (Fin 5)), Bool) → (∀ _ : ↥B2, Bool) :=
        fun w j ↦ match j with
          | ⟨⟨0, _⟩, _⟩ => w ⟨0, by simp [S2]⟩
          | ⟨⟨1, _⟩, _⟩ => w ⟨0, by simp [S2]⟩ && w ⟨1, by simp [S2]⟩
          | ⟨⟨2, _⟩, hj⟩ => False.elim (by dsimp at hj; revert hj; decide)
          | ⟨⟨3, _⟩, hj⟩ => False.elim (by dsimp at hj; revert hj; decide)
          | ⟨⟨4, _⟩, hj⟩ => False.elim (by dsimp at hj; revert hj; decide)
      let h2 : (∀ _ : (S2 : Set (Fin 5)), Bool) → (∀ _ : ↥C2, Bool) :=
        fun w _ ↦ (w ⟨0, by simp [S2]⟩ && w ⟨1, by simp [S2]⟩) && w ⟨2, by simp [S2]⟩
      have hA2 : coordBlock X A2 = fun ω ↦ f2 (coordBlock X C2 ω) (Z2 ω) := by
        funext ω; ext ⟨i, hi⟩
        have hi2 : 2 < i.val := (Finset.mem_filter.mp hi).2
        fin_cases i <;> simp_all [coordBlock_apply, f2, Z2, X]
      have hB2 : coordBlock X B2 = g2 ∘ W2 := by
        funext ω; ext ⟨j, hj⟩
        have hj2 : j.val < 2 := (Finset.mem_filter.mp hj).2
        fin_cases j <;> simp_all [coordBlock_apply, g2, W2, X]
      have hC2 : coordBlock X C2 = h2 ∘ W2 := by
        funext ω; ext ⟨k, hk⟩
        have hk2 : k = ⟨2, hm5⟩ := Finset.mem_singleton.mp hk
        subst hk2
        simp [coordBlock_apply, h2, W2, X]
      have hBCI := blockCondIndep_of_factors_indep hX A2 B2 C2 Measurable.of_discrete
        Measurable.of_discrete hW2Z2 (fun _ ↦ Measurable.of_discrete) Measurable.of_discrete
        Measurable.of_discrete hA2 hB2 hC2
      simpa [A2, B2, C2] using hBCI
  · exact not_indepFun_bool_five (fun ω ↦ ω 0) (fun ω ↦ ω 0 && ω 1)
      (by ext ω; simp [X]) (by ext ω; simp [X]) (by decide)
  · exact not_indepFun_bool_five (fun ω ↦ ω 0 && ω 1) (fun ω ↦ (ω 0 && ω 1) && ω 2)
      (by ext ω; simp [X]) (by ext ω; simp [X]) (by decide)
  · exact not_indepFun_bool_five (fun ω ↦ (ω 0 && ω 1) && ω 2)
      (fun ω ↦ ((ω 0 && ω 1) && ω 2) && ω 3)
      (by ext ω; simp [X]) (by ext ω; simp [X]) (by decide)
  · exact not_indepFun_bool_five (fun ω ↦ ((ω 0 && ω 1) && ω 2) && ω 3)
      (fun ω ↦ ((ω 0 && ω 1) && ω 2) && ω 4)
      (by ext ω; simp [X]) (by ext ω; simp [X]) (by decide)
  · intro hMC
    rw [isDiscreteMarkovChain_iff] at hMC
    have hstep := hMC 3 (by omega)
    have h2mem : (2 : Fin 5) ∈
        ((Finset.univ.filter fun j : Fin 5 ↦ j.val < 3 : Finset (Fin 5)) : Set (Fin 5)) := by
      simp
    have h423 :
        blockCondIndep X P ({4} : Set (Fin 5)) ({2} : Set (Fin 5)) ({3} : Set (Fin 5)) :=
      (isSemiGraphoid_blockCondIndep (μ := P) hX).mono_right
        (Set.singleton_subset_iff.mpr h2mem) hstep
    have hcoe : ∀ S : Finset (Fin 5),
        blockSigma X (S : Set (Fin 5)) = MeasurableSpace.comap (coordBlock X S) inferInstance :=
      fun S ↦ blockSigma_coe_eq_comap_finset_restrict X S
    have h4 := hcoe {4}
    have h2 := hcoe {2}
    have h3 := hcoe {3}
    simp only [Finset.coe_singleton] at h4 h2 h3
    have he4_comp : singletonCoordEquivCombined 4 ∘ coordBlock X {4} = X 4 := rfl
    have he23_comp : ((singletonCoordEquivCombined 2).prodCongr (singletonCoordEquivCombined 3)) ∘
        (fun ω ↦ (coordBlock X {2} ω, coordBlock X {3} ω)) = fun ω ↦ (X 2 ω, X 3 ω) := rfl
    rw [blockCondIndep_iff, h4, h2, h3,
      ← condEntropyRVReal_prod_right_eq_iff_subsigmaCondIndep (measurable_coordBlock hX {4})
        (measurable_coordBlock hX {2}) (measurable_coordBlock hX {3}),
      ← (condEntropyRVReal_comp_equiv_left (singletonCoordEquivCombined 4)
        (measurable_coordBlock hX {4}).aemeasurable
        ((measurable_coordBlock hX {2}).prodMk (measurable_coordBlock hX {3})).aemeasurable),
      ← (condEntropyRVReal_comp_equiv_left (singletonCoordEquivCombined 4)
        (measurable_coordBlock hX {4}).aemeasurable
        (measurable_coordBlock hX {3}).aemeasurable),
      he4_comp,
      ← (condEntropyRVReal_comp_equiv_right
        ((singletonCoordEquivCombined 2).prodCongr (singletonCoordEquivCombined 3))
        (hX 4).aemeasurable
        ((measurable_coordBlock hX {2}).prodMk (measurable_coordBlock hX {3})).aemeasurable),
      he23_comp,
      condEntropyRVReal_coordBlock_singleton X 3 (hX 4).aemeasurable (hX 3).aemeasurable] at h423
    have hcmi : condMutualInfoRVReal (X 4) (X 2) (X 3) P = 0 := by
      rw [condMutualInfoRVReal_eq_cond_sub (hX 4).aemeasurable (hX 2).aemeasurable
        (hX 3).aemeasurable, h423, sub_self]
    have hprod := (condMutualInfoRVReal_eq_zero_iff (hX 4).aemeasurable (hX 2).aemeasurable
      (hX 3).aemeasurable).mp hcmi true true false
    let n3 : (Fin 5 → Bool) → Bool := fun ω ↦ !(X 3 ω)
    have hnot : ∀ b : Bool, (b = false) = ((!b) = true) := fun b ↦ propext (by cases b <;> simp)
    have s423 :
        X 4 ⁻¹' ({true} : Set Bool) ∩
          (X 2 ⁻¹' ({true} : Set Bool) ∩ X 3 ⁻¹' ({false} : Set Bool)) =
          {ω | ((((ω 0 && ω 1) && ω 2) && ω 4) && ((ω 0 && ω 1) && ω 2) && n3 ω) = true} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
        Bool.and_eq_true, hnot, n3, X, and_assoc]
    have s3 : X 3 ⁻¹' ({false} : Set Bool) = {ω | n3 ω = true} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, hnot, n3]
    have s43 : X 4 ⁻¹' ({true} : Set Bool) ∩ X 3 ⁻¹' ({false} : Set Bool) =
        {ω | ((((ω 0 && ω 1) && ω 2) && ω 4) && n3 ω) = true} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
        Bool.and_eq_true, hnot, n3, X]
    have s23 :
        X 2 ⁻¹' ({true} : Set Bool) ∩ X 3 ⁻¹' ({false} : Set Bool) =
          {ω | (((ω 0 && ω 1) && ω 2) && n3 ω) = true} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
        Bool.and_eq_true, hnot, n3, X]
    rw [s423, s43, s23, s3, pi_uniform_bool_five_measureReal, pi_uniform_bool_five_measureReal,
      pi_uniform_bool_five_measureReal, pi_uniform_bool_five_measureReal] at hprod
    have c423 :
        (Finset.univ.filter fun ω : Fin 5 → Bool ↦
          ((((ω 0 && ω 1) && ω 2) && ω 4) && ((ω 0 && ω 1) && ω 2) && n3 ω) = true).card = 1 :=
      by decide
    have c3 : (Finset.univ.filter fun ω : Fin 5 → Bool ↦ n3 ω = true).card = 30 := by decide
    have c43 :
        (Finset.univ.filter fun ω : Fin 5 → Bool ↦
          ((((ω 0 && ω 1) && ω 2) && ω 4) && n3 ω) = true).card = 1 := by decide
    have c23 :
        (Finset.univ.filter fun ω : Fin 5 → Bool ↦
          (((ω 0 && ω 1) && ω 2) && n3 ω) = true).card = 2 := by decide
    rw [c423, c3, c43, c23] at hprod
    norm_num at hprod

end Papers.arxiv_2104_09925

end
