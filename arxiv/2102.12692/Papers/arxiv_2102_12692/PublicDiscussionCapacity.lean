module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aiden A Bruen, "New identities for the
   Shannon function and applications", arXiv:2102.12692 (v1), https://arxiv.org/abs/2102.12692.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12692.BinarySymmetricChannel

/-!
# Interactive Public Discussion and Secret-Key Capacity Upper Bound

Formalization of interactive public-discussion protocols (`PublicDiscussion`), the conditional
mutual-information data-processing inequality `condMutualInfoRVReal_publicDiscussion_le`, and the
Shannon capacity upper bound on common secret-key length over $n$ copies of a binary symmetric
channel (`secretKey_length_le_bsc_capacity` and `secretKey_length_le_bsc_capacity_of_ae`)
(`BruenNewIdentities.tex`, `arXiv:2102.12692v1`, Section 6).

## Main declarations

- `Papers.«arxiv-2102.12692».PublicDiscussion`,
  `Papers.«arxiv-2102.12692».PublicDiscussion.eval`,
  `Papers.«arxiv-2102.12692».PublicDiscussion.finite`.
- `Papers.«arxiv-2102.12692».condMutualInfoRVReal_publicDiscussion_le`.
- `Papers.«arxiv-2102.12692».secretKey_length_le_bsc_capacity`,
  `Papers.«arxiv-2102.12692».secretKey_length_le_bsc_capacity_of_ae`,
  `Papers.«arxiv-2102.12692».exists_secretKey_protocol_noiseless_witness`.

## Source correspondence

From `BruenNewIdentities.tex` (`arXiv:2102.12692v1`, Section 6,
`\label{section:ShannonLimitAppnsCrypt}`):
- Lines 767–772, 833–854: `PublicDiscussion`, `PublicDiscussion.eval`,
  `condMutualInfoRVReal_publicDiscussion_le`, `secretKey_length_le_bsc_capacity`,
  `secretKey_length_le_bsc_capacity_of_ae`.

## Formalization notes

None in Section 6.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_12692

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

private lemma log_two_pos_pdc : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)

private lemma log_two_ne_zero_pdc : Real.log (2 : ℝ) ≠ 0 := log_two_pos_pdc.ne'

section PublicDiscussionCapacityBound

universe u v w

/-- Interactive public-discussion protocol between Alice (observing `α`) and Bob (observing
`β`), producing a finite public transcript of type `τ`. -/
inductive PublicDiscussion (α : Type u) (β : Type v) : Type w → Type (max u v (w + 1))
  | init : PublicDiscussion α β PUnit.{w + 1}
  | aliceStep {τ γ : Type w} [Finite γ] (prev : PublicDiscussion α β τ) (f : α → τ → γ) :
      PublicDiscussion α β (τ × γ)
  | bobStep {τ γ : Type w} [Finite γ] (prev : PublicDiscussion α β τ) (g : β → τ → γ) :
      PublicDiscussion α β (τ × γ)

/-- Evaluates the interactive public-discussion transcript on Alice's observation `a` and Bob's
observation `b`. -/
@[expose] def PublicDiscussion.eval {α : Type u} {β : Type v} :
    ∀ {τ : Type w}, PublicDiscussion α β τ → α → β → τ
  | _, .init => fun _ _ ↦ PUnit.unit
  | _, @PublicDiscussion.aliceStep _ _ _ _ _ prev f => fun a b ↦ let t := prev.eval a b; (t, f a t)
  | _, @PublicDiscussion.bobStep _ _ _ _ _ prev g => fun a b ↦ let t := prev.eval a b; (t, g b t)

/-- Evaluation of the empty public-discussion transcript `PublicDiscussion.init`. -/
@[simp]
theorem PublicDiscussion.eval_init {α : Type u} {β : Type v} (a : α) (b : β) :
    (PublicDiscussion.init : PublicDiscussion α β PUnit.{w + 1}).eval a b = PUnit.unit := rfl

/-- Evaluation of an Alice broadcast step in `PublicDiscussion`. -/
@[simp]
theorem PublicDiscussion.eval_aliceStep {α : Type u} {β : Type v} {τ γ : Type w} [Finite γ]
    (prev : PublicDiscussion α β τ) (f : α → τ → γ) (a : α) (b : β) :
    (prev.aliceStep f).eval a b = (prev.eval a b, f a (prev.eval a b)) := rfl

/-- Evaluation of a Bob broadcast step in `PublicDiscussion`. -/
@[simp]
theorem PublicDiscussion.eval_bobStep {α : Type u} {β : Type v} {τ γ : Type w} [Finite γ]
    (prev : PublicDiscussion α β τ) (g : β → τ → γ) (a : α) (b : β) :
    (prev.bobStep g).eval a b = (prev.eval a b, g b (prev.eval a b)) := rfl

/-- Every transcript type produced by `PublicDiscussion` is finite. -/
theorem PublicDiscussion.finite {α : Type u} {β : Type v} :
    ∀ {τ : Type w}, PublicDiscussion α β τ → Finite τ
  | _, .init => inferInstance
  | _, @PublicDiscussion.aliceStep _ _ _ _ hγ prev _ => by
    have _ := prev.finite
    have _ := hγ
    exact inferInstance
  | _, @PublicDiscussion.bobStep _ _ _ _ hγ prev _ => by
    have _ := prev.finite
    have _ := hγ
    exact inferInstance

private lemma topMeasurableSingleton (α : Type*) : @MeasurableSingletonClass α ⊤ :=
  @MeasurableSingletonClass.mk α ⊤ fun _ ↦ trivial

private lemma discreteMeasurableSpace_eq_top {α : Type*} [Finite α] [m : MeasurableSpace α]
    [MeasurableSingletonClass α] : m = ⊤ :=
  MeasurableSpace.ext fun s ↦ ⟨fun _ ↦ trivial, fun _ ↦ (Set.toFinite s).measurableSet⟩

private lemma condMutualInfoRVReal_le_of_inst
    {Ω X Y Z : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    {iF₁ iF₂ : Fintype Z} {iM₁ iM₂ : MeasurableSpace Z}
    {iS₁ : @MeasurableSingletonClass Z iM₁} {iS₂ : @MeasurableSingletonClass Z iM₂}
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} {r : ℝ}
    (h : @condMutualInfoRVReal Ω X Y Z _ _ _ iF₂ _ _ iM₂ U V W P ≤ r) :
    @condMutualInfoRVReal Ω X Y Z _ _ _ iF₁ _ _ iM₁ U V W P ≤ r := by
  have _ : Finite Z := @Finite.of_fintype Z iF₁
  have hF : iF₁ = iF₂ := Subsingleton.elim _ _
  have hM : iM₁ = iM₂ :=
    (@discreteMeasurableSpace_eq_top Z _ iM₁ iS₁).trans
      (@discreteMeasurableSpace_eq_top Z _ iM₂ iS₂).symm
  subst hF hM
  exact h

private lemma condMutualInfoRVReal_step_alice
    {Ω X Y T₀ G : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y] [Fintype T₀] [Fintype G]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace T₀] [MeasurableSpace G]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    [MeasurableSingletonClass T₀] [MeasurableSingletonClass G]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → X} {V : Ω → Y} {T : Ω → T₀}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hT : AEMeasurable T P) (f : X → T₀ → G) :
    condMutualInfoRVReal U V (fun ω ↦ (T ω, f (U ω) (T ω))) P ≤
      condMutualInfoRVReal U V T P := by
  let F : Ω → G := fun ω ↦ f (U ω) (T ω)
  have hF : AEMeasurable F P :=
    (Measurable.of_discrete (f := fun p : X × T₀ ↦ f p.1 p.2)).comp_aemeasurable (hU.prodMk hT)
  have hev1 : condEntropyRVReal U (fun ω ↦ (T ω, F ω)) P =
      condEntropyRVReal U T P - condEntropyRVReal F T P := by
    have hL := condEntropyRVReal_prod_left hU hF hT
    have hdet : condEntropyRVReal F (fun ω ↦ (U ω, T ω)) P = 0 := by
      have heq : F = (fun p : X × T₀ ↦ f p.1 p.2) ∘ fun ω ↦ (U ω, T ω) := rfl
      rw [heq]
      exact condEntropyRVReal_comp_self Measurable.of_discrete (hU.prodMk hT)
    have hswap1 : condEntropyRVReal (fun ω ↦ (U ω, F ω)) T P =
        condEntropyRVReal (fun ω ↦ (F ω, U ω)) T P := by
      have heq : (⇑(MeasurableEquiv.prodComm (α := G) (β := X)) ∘ fun ω ↦ (F ω, U ω)) =
          fun ω ↦ (U ω, F ω) := rfl
      rw [← heq]
      exact condEntropyRVReal_comp_equiv_left (MeasurableEquiv.prodComm (α := G) (β := X))
        (hF.prodMk hU) hT
    have hR := condEntropyRVReal_prod_left hF hU hT
    have hswap2 : condEntropyRVReal U (fun ω ↦ (F ω, T ω)) P =
        condEntropyRVReal U (fun ω ↦ (T ω, F ω)) P := by
      have heq : (⇑(MeasurableEquiv.prodComm (α := G) (β := T₀)) ∘ fun ω ↦ (F ω, T ω)) =
          fun ω ↦ (T ω, F ω) := rfl
      simpa only [heq] using
        (condEntropyRVReal_comp_equiv_right (MeasurableEquiv.prodComm (α := G) (β := T₀))
          hU (hF.prodMk hT)).symm
    linarith
  have hev2 : condEntropyRVReal U (fun ω ↦ (V ω, (T ω, F ω))) P =
      condEntropyRVReal U (fun ω ↦ (V ω, T ω)) P - condEntropyRVReal F (fun ω ↦ (V ω, T ω)) P := by
    have hL := condEntropyRVReal_prod_left hU hF (hV.prodMk hT)
    have hdet : condEntropyRVReal F (fun ω ↦ (U ω, (V ω, T ω))) P = 0 := by
      have heq : F = (fun p : X × (Y × T₀) ↦ f p.1 p.2.2) ∘ fun ω ↦ (U ω, (V ω, T ω)) := rfl
      rw [heq]
      exact condEntropyRVReal_comp_self Measurable.of_discrete (hU.prodMk (hV.prodMk hT))
    have hswap1 : condEntropyRVReal (fun ω ↦ (U ω, F ω)) (fun ω ↦ (V ω, T ω)) P =
        condEntropyRVReal (fun ω ↦ (F ω, U ω)) (fun ω ↦ (V ω, T ω)) P := by
      have heq : (⇑(MeasurableEquiv.prodComm (α := G) (β := X)) ∘ fun ω ↦ (F ω, U ω)) =
          fun ω ↦ (U ω, F ω) := rfl
      rw [← heq]
      exact condEntropyRVReal_comp_equiv_left (MeasurableEquiv.prodComm (α := G) (β := X))
        (hF.prodMk hU) (hV.prodMk hT)
    have hR := condEntropyRVReal_prod_left hF hU (hV.prodMk hT)
    let eR : (G × (Y × T₀)) ≃ᵐ (Y × (T₀ × G)) :=
      ⟨{ toFun := fun p ↦ (p.2.1, (p.2.2, p.1))
         invFun := fun p ↦ (p.2.2, (p.1, p.2.1))
         left_inv := fun ⟨_, _, _⟩ ↦ rfl
         right_inv := fun ⟨_, _, _⟩ ↦ rfl }, Measurable.of_discrete, Measurable.of_discrete⟩
    have hswap2 : condEntropyRVReal U (fun ω ↦ (F ω, (V ω, T ω))) P =
        condEntropyRVReal U (fun ω ↦ (V ω, (T ω, F ω))) P := by
      have heq : (⇑eR ∘ fun ω ↦ (F ω, (V ω, T ω))) = fun ω ↦ (V ω, (T ω, F ω)) := rfl
      simpa only [heq] using
        (condEntropyRVReal_comp_equiv_right eR hU (hF.prodMk (hV.prodMk hT))).symm
    linarith
  have hmi1 := condMutualInfoRVReal_eq_cond_sub hU hV (hT.prodMk hF)
  have hmi2 := condMutualInfoRVReal_eq_cond_sub hU hV hT
  have hmi3 := condMutualInfoRVReal_eq_cond_sub hF hV hT
  have hnn := condMutualInfoRVReal_nonneg hF hV hT
  dsimp only [F] at hev1 hev2 hmi1 hmi3 hnn
  linarith

private lemma condMutualInfoRVReal_init
    {Ω X Y Z : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y] [Fintype Z]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [MeasurableSingletonClass Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → X} {V : Ω → Y}
    (z : Z) (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condMutualInfoRVReal U V (fun _ : Ω ↦ z) P = (mutualInfoRV U V P).toReal := by
  rw [condMutualInfoRVReal_def, condEntropyRVReal_const_right z hU,
    condEntropyRVReal_const_right z hV, condEntropyRVReal_const_right z (hU.prodMk hV),
    toReal_mutualInfoRV_eq_add_sub_joint hU hV]

private lemma condMutualInfoRVReal_comm_with
    {Ω X Y Z : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y] (iFZ : Fintype Z)
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [MeasurableSingletonClass Z]
    {P : Measure Ω} {U : Ω → X} {V : Ω → Y} {W : Ω → Z}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    @condMutualInfoRVReal Ω X Y Z _ _ _ iFZ _ _ _ U V W P =
      @condMutualInfoRVReal Ω Y X Z _ _ _ iFZ _ _ _ V U W P :=
  let _ := iFZ
  condMutualInfoRVReal_comm hU hV hW

/-- Data-processing inequality for interactive public discussion: conditional mutual information
$I(X; Y \mid M)$ given the full transcript $M = d.\mathrm{eval}(X, Y)$ never exceeds $I(X; Y)$. -/
theorem condMutualInfoRVReal_publicDiscussion_le
    {Ω : Type*} {α : Type u} {β : Type v} {τ : Type w}
    [MeasurableSpace Ω] [Fintype α] [Fintype β] [iFτ : Fintype τ]
    [MeasurableSpace α] [MeasurableSpace β] [iMτ : MeasurableSpace τ]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [iSτ : MeasurableSingletonClass τ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (d : PublicDiscussion α β τ) :
    condMutualInfoRVReal X Y (fun ω ↦ d.eval (X ω) (Y ω)) P ≤
      (mutualInfoRV X Y P).toReal := by
  have hmain : ∀ {τ' : Type w} (d' : PublicDiscussion α β τ') (iF : Fintype τ'),
      @condMutualInfoRVReal Ω α β τ' _ _ _ iF _ _ ⊤ X Y
        (fun ω ↦ d'.eval (X ω) (Y ω)) P ≤
        (mutualInfoRV X Y P).toReal := by
    intro τ' d'
    induction d' with
    | init =>
      intro iF
      let _ := iF
      let _ : MeasurableSpace PUnit.{w + 1} := ⊤
      have _ := topMeasurableSingleton PUnit.{w + 1}
      exact condMutualInfoRVReal_le_of_inst (iF₁ := iF) (iF₂ := iF)
        (iM₁ := ⊤) (iM₂ := inferInstance) (iS₁ := topMeasurableSingleton _)
        (iS₂ := inferInstance) (condMutualInfoRVReal_init PUnit.unit hX hY).le
    | @aliceStep τ₀ γ hγ prev f ih =>
      intro iF
      have _ := prev.finite
      let iFτ₀ := Fintype.ofFinite τ₀
      let iFγ := Fintype.ofFinite γ
      let _ : MeasurableSpace τ₀ := ⊤
      have _ := topMeasurableSingleton τ₀
      let _ : MeasurableSpace γ := ⊤
      have _ := topMeasurableSingleton γ
      refine condMutualInfoRVReal_le_of_inst (iF₁ := iF)
        (iF₂ := @instFintypeProd τ₀ γ iFτ₀ iFγ) (iM₁ := ⊤)
        (iM₂ := @Prod.instMeasurableSpace τ₀ γ ⊤ ⊤)
        (iS₁ := topMeasurableSingleton _)
        (iS₂ := @Prod.instMeasurableSingletonClass τ₀ γ ⊤ ⊤
          (topMeasurableSingleton τ₀) (topMeasurableSingleton γ)) ?_
      have hT_meas : AEMeasurable (fun ω ↦ prev.eval (X ω) (Y ω)) P :=
        (Measurable.of_discrete (f := fun p : α × β ↦ prev.eval p.1 p.2)).comp_aemeasurable
          (hX.prodMk hY)
      have hstep := condMutualInfoRVReal_step_alice hX hY hT_meas f
      exact hstep.trans (ih iFτ₀)
    | @bobStep τ₀ γ hγ prev g ih =>
      intro iF
      have _ := prev.finite
      let iFτ₀ := Fintype.ofFinite τ₀
      let iFγ := Fintype.ofFinite γ
      let _ : MeasurableSpace τ₀ := ⊤
      have _ := topMeasurableSingleton τ₀
      let _ : MeasurableSpace γ := ⊤
      have _ := topMeasurableSingleton γ
      refine condMutualInfoRVReal_le_of_inst (iF₁ := iF)
        (iF₂ := @instFintypeProd τ₀ γ iFτ₀ iFγ) (iM₁ := ⊤)
        (iM₂ := @Prod.instMeasurableSpace τ₀ γ ⊤ ⊤)
        (iS₁ := topMeasurableSingleton _)
        (iS₂ := @Prod.instMeasurableSingletonClass τ₀ γ ⊤ ⊤
          (topMeasurableSingleton τ₀) (topMeasurableSingleton γ)) ?_
      have hT_meas : AEMeasurable (fun ω ↦ prev.eval (X ω) (Y ω)) P :=
        (Measurable.of_discrete (f := fun p : α × β ↦ prev.eval p.1 p.2)).comp_aemeasurable
          (hX.prodMk hY)
      have hW_meas : AEMeasurable
          (fun ω ↦ (prev.eval (X ω) (Y ω), g (Y ω) (prev.eval (X ω) (Y ω)))) P :=
        (Measurable.of_discrete
          (f := fun p : α × β ↦ (prev.eval p.1 p.2, g p.2 (prev.eval p.1 p.2)))).comp_aemeasurable
          (hX.prodMk hY)
      have hcomm1 := condMutualInfoRVReal_comm_with (@instFintypeProd τ₀ γ iFτ₀ iFγ) hX hY hW_meas
      have hcomm2 := condMutualInfoRVReal_comm_with iFτ₀ hX hY hT_meas
      have hstep := condMutualInfoRVReal_step_alice hY hX hT_meas g
      exact (hcomm1.le.trans (hstep.trans hcomm2.symm.le)).trans (ih iFτ₀)
  exact condMutualInfoRVReal_le_of_inst (iF₁ := iFτ) (iF₂ := iFτ) (iM₁ := iMτ) (iM₂ := ⊤)
    (iS₁ := iSτ) (iS₂ := topMeasurableSingleton τ) (hmain d iFτ)

private lemma uniformFintype_fin_bool_eq_pi_pdc (k : ℕ) :
    PMF.uniformFintype (Fin k → Bool) = PMF.pi fun _ : Fin k ↦ PMF.uniformFintype Bool := by
  ext x
  rw [PMF.uniformFintype_apply, PMF.pi_apply]
  simp [PMF.uniformFintype_apply, ← ENNReal.inv_pow]

/-- Shannon capacity upper bound on secret-key length with interactive public discussion
(`BruenNewIdentities.tex` lines 767–772, 833–854): if `(A, B)` follows `bscJointPMF n p`,
`d` produces a public transcript `M = d.eval A B`, Alice and Bob extract `k`-bit keys
`U = K_A A M` and `V = K_B B M` where `U` is uniform and independent of `M`, and `ε = P(U ≠ V)`
is the disagreement probability, then
$$k(1 - \varepsilon) - H_2(\varepsilon) \le n(1 - H_2(p)).$$ -/
theorem secretKey_length_le_bsc_capacity {n k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {τ : Type*} [Finite τ] [MeasurableSpace τ] [MeasurableSingletonClass τ]
    (d : PublicDiscussion (Fin n → Bool) (Fin n → Bool) τ)
    (K_A K_B : (Fin n → Bool) → τ → (Fin k → Bool))
    (hunif : (bscJointPMF n p hp0 hp1).map (fun ω ↦ K_A ω.1 (d.eval ω.1 ω.2)) =
      PMF.uniformFintype (Fin k → Bool))
    (hsec : (fun ω ↦ K_A ω.1 (d.eval ω.1 ω.2)) ⟂ᵢ[(bscJointPMF n p hp0 hp1).toMeasure]
      (fun ω ↦ d.eval ω.1 ω.2)) :
    let P := (bscJointPMF n p hp0 hp1).toMeasure
    let ε := P.real {ω | K_A ω.1 (d.eval ω.1 ω.2) ≠ K_B ω.2 (d.eval ω.1 ω.2)}
    (k : ℝ) * (1 - ε) - Real.qaryEntropyBase 2 ε ≤ (n : ℝ) * (1 - Real.qaryEntropyBase 2 p) := by
  let _ := Fintype.ofFinite τ
  intro P ε
  have hcap_nonneg : 0 ≤ (n : ℝ) * (1 - Real.qaryEntropyBase 2 p) := by
    exact mul_nonneg (Nat.cast_nonneg n)
      (sub_nonneg.mpr (Real.qaryEntropyBase_le_one (by norm_num) hp0 hp1))
  by_cases hk : k = 0
  · subst hk
    have hε0 : 0 ≤ ε := measureReal_nonneg
    have hε1 : ε ≤ 1 := by
      have hprob : IsProbabilityMeasure P := inferInstance
      exact (measureReal_mono (μ := P) (Set.subset_univ _)).trans_eq
        (by rw [Measure.real, measure_univ, ENNReal.toReal_one])
    have hent_nn : 0 ≤ Real.qaryEntropyBase 2 ε := Real.qaryEntropyBase_nonneg 2 hε0 hε1
    simp only [Nat.cast_zero, zero_mul, zero_sub]
    linarith
  · have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk
    let M : (Fin n → Bool) × (Fin n → Bool) → τ := fun ω ↦ d.eval ω.1 ω.2
    let U : (Fin n → Bool) × (Fin n → Bool) → (Fin k → Bool) := fun ω ↦ K_A ω.1 (M ω)
    let V : (Fin n → Bool) × (Fin n → Bool) → (Fin k → Bool) := fun ω ↦ K_B ω.2 (M ω)
    have hM_meas : AEMeasurable M P := Measurable.of_discrete.aemeasurable
    have hU_meas : AEMeasurable U P := Measurable.of_discrete.aemeasurable
    have hU_ent : shannonEntropyRVBits U P = (k : ℝ) := by
      rw [shannonEntropyRVBits_toMeasure _ Measurable.of_discrete,
        show (bscJointPMF n p hp0 hp1).map U = PMF.uniformFintype (Fin k → Bool) from hunif,
        uniformFintype_fin_bool_eq_pi_pdc, pmfEntropyBase_pi]
      simp only [pmfEntropyBase_two_bool, PMF.uniformFintype_apply, Fintype.card_bool,
        Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      rw [← one_div, Real.qaryEntropyBase_two_half]
      simp
    have hU_ind : condEntropyRVReal U M P = shannonEntropyRVReal U P :=
      (condEntropyRVReal_eq_shannonEntropyRVReal_iff hU_meas hM_meas).mpr hsec
    have hU_ent_real : shannonEntropyRVReal U P = (k : ℝ) * Real.log 2 := by
      rw [shannonEntropyRVBits_def] at hU_ent
      exact (div_eq_iff log_two_ne_zero_pdc).mp hU_ent
    have hcard : 2 ≤ Fintype.card (Fin k → Bool) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      exact le_self_pow₀ (by norm_num) hk
    let gHat : (Fin n → Bool) × τ → (Fin k → Bool) := fun p ↦ K_B p.1 p.2
    have hε_eq : P.real {ω | gHat (Prod.snd ω, M ω) ≠ U ω} = ε := by
      congr 1; ext ω; simp [gHat, U, M, ne_comm]
    have hfano := condEntropyRVReal_le_binEntropy_add_mul_log (P := P)
      (V := fun ω ↦ (Prod.snd ω, M ω)) hcard hU_meas
      (measurable_snd.prodMk Measurable.of_discrete).aemeasurable
      (gHat := gHat) Measurable.of_discrete
    rw [hε_eq] at hfano
    have hcard_log : Real.log ((Fintype.card (Fin k → Bool) : ℝ) - 1) ≤ (k : ℝ) * Real.log 2 := by
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k - 1 := by
        have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ k :=
          le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 2) hk
        linarith
      have hlt : ((Fintype.card (Fin k → Bool) : ℝ) - 1) ≤ (2 : ℝ) ^ k := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
        norm_num
      have hlog_le : Real.log ((Fintype.card (Fin k → Bool) : ℝ) - 1) ≤ Real.log ((2 : ℝ) ^ k) :=
        Real.log_le_log (by simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using
          hpow_pos) hlt
      simpa [Real.log_pow] using hlog_le
    have hfano' : condEntropyRVReal U (fun ω ↦ (Prod.snd ω, M ω)) P ≤
        Real.binEntropy ε + ε * ((k : ℝ) * Real.log 2) :=
      hfano.trans (add_le_add_right
        (mul_le_mul_of_nonneg_left hcard_log measureReal_nonneg) _)
    have hUM_prod : condEntropyRVReal U (fun ω ↦ (Prod.snd ω, M ω)) P =
        condEntropyRVReal U M P - condMutualInfoRVReal U Prod.snd M P := by
      rw [condMutualInfoRVReal_eq_cond_sub hU_meas measurable_snd.aemeasurable hM_meas]
      ring
    have hUY_le_XY : condMutualInfoRVReal U Prod.snd M P ≤
        condMutualInfoRVReal Prod.fst Prod.snd M P := by
      have hcomp : condEntropyRVReal Prod.snd (fun ω ↦ (Prod.fst ω, M ω)) P ≤
          condEntropyRVReal Prod.snd (fun ω ↦ (U ω, M ω)) P := by
        have hfun : (fun ω ↦ (U ω, M ω)) =
            (fun p : (Fin n → Bool) × τ ↦ (K_A p.1 p.2, p.2)) ∘
              fun ω ↦ (Prod.fst ω, M ω) := rfl
        rw [hfun]
        exact condEntropyRVReal_le_comp_right measurable_snd.aemeasurable
          (measurable_fst.prodMk Measurable.of_discrete).aemeasurable Measurable.of_discrete
      rw [condMutualInfoRVReal_comm hU_meas measurable_snd.aemeasurable hM_meas,
        condMutualInfoRVReal_eq_cond_sub measurable_snd.aemeasurable hU_meas hM_meas,
        condMutualInfoRVReal_comm measurable_fst.aemeasurable measurable_snd.aemeasurable hM_meas,
        condMutualInfoRVReal_eq_cond_sub measurable_snd.aemeasurable measurable_fst.aemeasurable
          hM_meas]
      linarith
    have hdp := condMutualInfoRVReal_publicDiscussion_le
      (P := P) measurable_fst.aemeasurable measurable_snd.aemeasurable d
    have hMI_eq : (mutualInfoRV Prod.fst Prod.snd P).toReal / Real.log 2 =
        (n : ℝ) * (1 - Real.qaryEntropyBase 2 p) := by
      have hsub := toReal_mutualInfoRV_eq_sub_condEntropyRVReal (P := P)
        measurable_fst.aemeasurable measurable_snd.aemeasurable
      have hXY := bsc_extension_entropies_and_capacity n p hp0 hp1
      have hfst : shannonEntropyRVReal Prod.fst P = (n : ℝ) * Real.log 2 := by
        have hx := hXY.1
        rw [shannonEntropyRVBits_def] at hx
        exact (div_eq_iff log_two_ne_zero_pdc).mp hx
      have hcond : condEntropyRVReal Prod.fst Prod.snd P =
          ((n : ℝ) * Real.qaryEntropyBase 2 p) * Real.log 2 := by
        have hc := hXY.2.2.1
        rw [condEntropyRVBits_def] at hc
        exact (div_eq_iff log_two_ne_zero_pdc).mp hc
      rw [hsub, hfst, hcond]
      field_simp [log_two_ne_zero_pdc]
    have hcomb : (k : ℝ) * Real.log 2 - (Real.binEntropy ε + ε * ((k : ℝ) * Real.log 2)) ≤
        (n : ℝ) * (1 - Real.qaryEntropyBase 2 p) * Real.log 2 := by
      have hMI_real : (mutualInfoRV Prod.fst Prod.snd P).toReal =
          (n : ℝ) * (1 - Real.qaryEntropyBase 2 p) * Real.log 2 :=
        (div_eq_iff log_two_ne_zero_pdc).mp hMI_eq
      dsimp only [M] at hU_ind hfano' hUM_prod hUY_le_XY hdp
      linarith
    have hdiv := div_le_div_of_nonneg_right hcomb log_two_pos_pdc.le
    rw [Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two]
    have hnorm : ((k : ℝ) * Real.log 2 - (Real.binEntropy ε + ε * ((k : ℝ) * Real.log 2))) /
        Real.log 2 = (k : ℝ) * (1 - ε) - Real.binEntropy ε / Real.log 2 := by
      field_simp [log_two_ne_zero_pdc]
      ring
    have hnormR : ((n : ℝ) * (1 - Real.qaryEntropyBase 2 p) * Real.log 2) / Real.log 2 =
        (n : ℝ) * (1 - Real.qaryEntropyBase 2 p) := by
      field_simp [log_two_ne_zero_pdc]
    linarith

/-- Almost-sure secret-key capacity bound: when `U = K_A(A, M)` and `V = K_B(B, M)` agree
almost surely (`ε = 0`), `(k : ℝ) ≤ (n : ℝ) * (1 - Real.qaryEntropyBase 2 p)`. -/
theorem secretKey_length_le_bsc_capacity_of_ae {n k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {τ : Type*} [Finite τ] [MeasurableSpace τ] [MeasurableSingletonClass τ]
    (d : PublicDiscussion (Fin n → Bool) (Fin n → Bool) τ)
    (K_A K_B : (Fin n → Bool) → τ → (Fin k → Bool))
    (hagree : ∀ᵐ ω ∂(bscJointPMF n p hp0 hp1).toMeasure,
      K_A ω.1 (d.eval ω.1 ω.2) = K_B ω.2 (d.eval ω.1 ω.2))
    (hunif : (bscJointPMF n p hp0 hp1).map (fun ω ↦ K_A ω.1 (d.eval ω.1 ω.2)) =
      PMF.uniformFintype (Fin k → Bool))
    (hsec : (fun ω ↦ K_A ω.1 (d.eval ω.1 ω.2)) ⟂ᵢ[(bscJointPMF n p hp0 hp1).toMeasure]
      (fun ω ↦ d.eval ω.1 ω.2)) :
    (k : ℝ) ≤ (n : ℝ) * (1 - Real.qaryEntropyBase 2 p) := by
  have hmain := secretKey_length_le_bsc_capacity hp0 hp1 d K_A K_B hunif hsec
  dsimp only at hmain
  have hnull : (bscJointPMF n p hp0 hp1).toMeasure
      {ω | K_A ω.1 (d.eval ω.1 ω.2) ≠ K_B ω.2 (d.eval ω.1 ω.2)} = 0 :=
    ae_iff.mp hagree
  have hε : (bscJointPMF n p hp0 hp1).toMeasure.real
      {ω | K_A ω.1 (d.eval ω.1 ω.2) ≠ K_B ω.2 (d.eval ω.1 ω.2)} = 0 := by
    simp [Measure.real, hnull]
  rw [hε, Real.qaryEntropyBase_zero] at hmain
  linarith

/-- Non-degenerate noiseless-channel witness (`p = 1`) showing that
`secretKey_length_le_bsc_capacity_of_ae` is non-vacuous and tight (`k = n = n (1 - H_2(1))`). -/
theorem exists_secretKey_protocol_noiseless_witness (n : ℕ) :
    ∃ (τ : Type) (_ : Fintype τ) (_ : MeasurableSpace τ) (_ : MeasurableSingletonClass τ)
      (d : PublicDiscussion (Fin n → Bool) (Fin n → Bool) τ)
      (K_A K_B : (Fin n → Bool) → τ → (Fin n → Bool)),
      (∀ᵐ ω ∂(bscJointPMF n 1 (by norm_num) (by norm_num)).toMeasure,
        K_A ω.1 (d.eval ω.1 ω.2) = K_B ω.2 (d.eval ω.1 ω.2)) ∧
      (bscJointPMF n 1 (by norm_num) (by norm_num)).map
          (fun ω ↦ K_A ω.1 (d.eval ω.1 ω.2)) =
        PMF.uniformFintype (Fin n → Bool) ∧
      (fun ω ↦ K_A ω.1 (d.eval ω.1 ω.2))
          ⟂ᵢ[(bscJointPMF n 1 (by norm_num) (by norm_num)).toMeasure]
        (fun ω ↦ d.eval ω.1 ω.2) ∧
      (n : ℝ) = (n : ℝ) * (1 - Real.qaryEntropyBase 2 1) := by
  refine ⟨PUnit, inferInstance, ⊤, topMeasurableSingleton PUnit,
    PublicDiscussion.init, fun a _ ↦ a, fun b _ ↦ b, ?_, ?_, ?_, ?_⟩
  · rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff _ (Set.toFinite _).measurableSet, Set.disjoint_left]
    rintro ⟨a, b⟩ hsupp hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have hzero : bscJointPMF n 1 (by norm_num) (by norm_num) (a, b) = 0 := by
      rw [bscJointPMF_def, channelJointPMF_apply, dmcExtend_apply, PMF.pi_apply]
      have hfac : bscChannel 1 (by norm_num) (by norm_num) (a i) (b i) = 0 := by
        simp [bscChannel_def, binarySymmetricChannel_apply, hi.symm]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hfac, mul_zero]
    exact (PMF.mem_support_iff _ _).mp hsupp hzero
  · exact map_fst_channelJointPMF _ _
  · exact indepFun_const_right Prod.fst PUnit.unit
  · rw [Real.qaryEntropyBase_one]
    norm_num

end PublicDiscussionCapacityBound

end Papers.arxiv_2102_12692

end
