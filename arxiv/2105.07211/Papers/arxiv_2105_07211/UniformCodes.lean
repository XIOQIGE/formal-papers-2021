module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yucheng Liu, Lawrence Ong, Parastoo
   Sadeghi, Neda Aboutorab, Arman Sharififar, "On Converse Results for Secure Index Coding",
   arXiv:2105.07211 (v1), https://arxiv.org/abs/2105.07211. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07211.Model

/-!
# Uniform-Length Secure Index Codes and Figure 1 Toy Example (`arXiv:2105.07211v1`)

Uniform-length (`t_i = k`) and unit-length (`t_i = 1`) deterministic secure index code
constructions, bit-mask weak-security criteria, and the four-message Figure 1 toy example
achieving symmetric rate `1 / 2` (`main_results.tex`, Section II-A, Figure 1) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `uniformBitCode`, `uniformBitCode_codeRate_two_pow`, `isValidSecureCode_uniformBitCode`.
- `uniformBitVecCode`, `uniformBitVecCode_codeRate`, `isValidSecureCode_uniformBitVecCode`.
- `encodeBoolPair`, `unitBitCode`, `unitBitCode_codeRate_four`, `unitBitCode_codeRate_two`,
  `isValidSecureCode_unitBitCode`.
- `toyExampleProblem`, `toyExampleProblem_hasLegitReceiver`, `not_isNonSecure_toyExampleProblem`,
  `toyExampleCode`, `toyExampleCode_valid`, `toyExampleProblem_isSymmAchievable_half`,
  `toyExampleProblem_isFeasible`.

## Source correspondence

- `arXiv:2105.07211v1`, `main_results.tex`, Section II-A, Figure 1: `toyExampleProblem`,
  `toyExampleCode`,
  `toyExampleCode_valid`, `toyExampleProblem_isSymmAchievable_half`,
  `toyExampleProblem_isFeasible`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_07211

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory InformationTheory

section UniformBitCodes

private lemma measurableSet_of_finite {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Set α) : MeasurableSet s := by
  classical
  rw [show s = ⋃ a ∈ s.toFinite.toFinset, ({a} : Set α) by ext a; simp]
  exact Finset.measurableSet_biUnion _ fun a _ ↦ measurableSet_singleton a

private lemma measurable_of_finite {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun s _ ↦ measurableSet_of_finite (f ⁻¹' s)

private lemma measure_eq_of_singleton_eq {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} (h : ∀ x : α, μ {x} = ν {x}) : μ = ν := by
  classical
  ext s _; rw [show s = ((s.toFinite.toFinset : Finset α) : Set α) by simp,
    ← sum_measure_singleton, ← sum_measure_singleton]
  exact Finset.sum_congr rfl fun x _ ↦ h x

private lemma uniformFintype_map_prod_equiv {α β γ : Type*}
    [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [Nonempty β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [Fintype γ] [Nonempty γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (e : α ≃ β × γ) :
    (PMF.uniformFintype α).toMeasure.map e =
      (PMF.uniformFintype β).toMeasure.prod (PMF.uniformFintype γ).toMeasure := by
  refine measure_eq_of_singleton_eq fun ⟨b, c⟩ ↦ ?_
  rw [Measure.map_apply (measurable_of_finite e) (measurableSet_singleton (b, c)),
    show e ⁻¹' ({(b, c)} : Set (β × γ)) = {e.symm (b, c)} by ext a; simp [e.eq_symm_apply],
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformFintype_apply,
    ← Set.singleton_prod_singleton, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b), PMF.uniformFintype_apply,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c), PMF.uniformFintype_apply,
    show Fintype.card α = Fintype.card β * Fintype.card γ by
      rw [Fintype.card_congr e, Fintype.card_prod],
    Nat.cast_mul, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
      (Or.inl (ENNReal.natCast_ne_top _))]

private abbrev tUnif (n k : ℕ) : Fin n → ℕ := fun _ ↦ k

private def xorMsg {n k : ℕ} (x mask : MsgSpace (tUnif n k)) : MsgSpace (tUnif n k) :=
  fun s q ↦ bne (x s q) (mask s q)

private def applyMaskPrefix {n k : ℕ} (mask : Fin k → MsgSpace (tUnif n k)) :
    (r : ℕ) → r ≤ k → (Fin k → Bool) → MsgSpace (tUnif n k) → MsgSpace (tUnif n k)
  | 0, _, _, x => x
  | r + 1, hr, u, x =>
      let y := applyMaskPrefix mask r (Nat.le_of_succ_le hr) u x
      if u ⟨r, hr⟩ then xorMsg y (mask ⟨r, hr⟩) else y

private lemma applyMaskPrefix_xorMsg {n k : ℕ} (mask : Fin k → MsgSpace (tUnif n k))
    (u : Fin k → Bool) (m₀ : MsgSpace (tUnif n k)) :
    ∀ (r : ℕ) (hr : r ≤ k) (x : MsgSpace (tUnif n k)),
      applyMaskPrefix mask r hr u (xorMsg x m₀) = xorMsg (applyMaskPrefix mask r hr u x) m₀
  | 0, _, _ => rfl
  | r + 1, hr, x => by
      have ih := applyMaskPrefix_xorMsg mask u m₀ r (Nat.le_of_succ_le hr) x
      dsimp only [applyMaskPrefix]
      rw [ih]; split_ifs
      · funext s q; dsimp [xorMsg]
        cases applyMaskPrefix mask r (Nat.le_of_succ_le hr) u x s q <;>
          cases m₀ s q <;> cases mask ⟨r, hr⟩ s q <;> rfl
      · rfl

private lemma applyMaskPrefix_involutive {n k : ℕ} (mask : Fin k → MsgSpace (tUnif n k))
    (u : Fin k → Bool) :
    ∀ (r : ℕ) (hr : r ≤ k) (x : MsgSpace (tUnif n k)),
      applyMaskPrefix mask r hr u (applyMaskPrefix mask r hr u x) = x
  | 0, _, _ => rfl
  | r + 1, hr, x => by
      have ih := applyMaskPrefix_involutive mask u r (Nat.le_of_succ_le hr) x
      dsimp only [applyMaskPrefix]
      by_cases hu : u ⟨r, hr⟩
      · simp only [hu, ↓reduceIte, applyMaskPrefix_xorMsg, ih]
        funext s q; dsimp [xorMsg]; cases x s q <;> cases mask ⟨r, hr⟩ s q <;> rfl
      · simp [hu, ih]

private lemma applyMaskPrefix_coord_j {n k : ℕ} {j : Fin n}
    (mask : Fin k → MsgSpace (tUnif n k))
    (hmask_j : ∀ (b q : Fin k), mask b j q = decide (q = b)) (u : Fin k → Bool) :
    ∀ (r : ℕ) (hr : r ≤ k) (x : MsgSpace (tUnif n k)) (q : Fin k),
      applyMaskPrefix mask r hr u x j q = if q.1 < r then bne (x j q) (u q) else x j q
  | 0, _, _, _ => by simp [applyMaskPrefix]
  | r + 1, hr, x, q => by
      have ih := applyMaskPrefix_coord_j mask hmask_j u r (Nat.le_of_succ_le hr) x q
      dsimp only [applyMaskPrefix]
      by_cases hlt : q.1 < r
      · have hlt' : q.1 < r + 1 := Nat.lt_succ_of_lt hlt
        have hne : q ≠ ⟨r, hr⟩ := fun heq ↦ (Nat.ne_of_lt hlt) (congrArg Fin.val heq)
        by_cases hu : u ⟨r, hr⟩
        · simp [hu, xorMsg, ih, hlt, hlt', hmask_j ⟨r, hr⟩ q, hne]
        · simp [hu, ih, hlt, hlt']
      · by_cases heq_val : q.1 = r
        · have hq : q = ⟨r, hr⟩ := Fin.ext heq_val
          subst hq
          by_cases hu : u ⟨r, hr⟩
          · simp [hu, xorMsg, ih, hmask_j ⟨r, hr⟩ ⟨r, hr⟩]
          · simp [hu, ih]
        · have hnlt' : ¬ q.1 < r + 1 := by omega
          have hne : q ≠ ⟨r, hr⟩ := fun heq ↦ heq_val (congrArg Fin.val heq)
          by_cases hu : u ⟨r, hr⟩
          · simp [hu, xorMsg, ih, hlt, hnlt', hmask_j ⟨r, hr⟩ q, hne]
          · simp [hu, ih, hlt, hnlt']

private def multiBitFlipEquiv {n k : ℕ} {j : Fin n} (mask : Fin k → MsgSpace (tUnif n k))
    (hmask_j : ∀ (b q : Fin k), mask b j q = decide (q = b)) :
    MsgSpace (tUnif n k) ≃
      (Fin k → Bool) × { y : MsgSpace (tUnif n k) // ∀ q : Fin k, y j q = false } where
  toFun x := (x j, ⟨applyMaskPrefix mask k le_rfl (x j) x, fun q ↦ by
    rw [applyMaskPrefix_coord_j mask hmask_j (x j) k le_rfl x q,
      ite_eq_left_iff.mpr fun h ↦ absurd q.2 h]; simp⟩)
  invFun p := applyMaskPrefix mask k le_rfl p.1 p.2.1
  left_inv x := by
    dsimp only; exact applyMaskPrefix_involutive mask (x j) k le_rfl x
  right_inv := fun ⟨u, y, hy⟩ ↦ by
    have hu_eq : applyMaskPrefix mask k le_rfl u y j = u := by
      funext q
      rw [applyMaskPrefix_coord_j mask hmask_j u k le_rfl y q,
        ite_eq_left_iff.mpr fun h ↦ absurd q.2 h, hy q]; simp
    ext1
    · exact hu_eq
    · apply Subtype.ext; dsimp only
      rw [hu_eq, applyMaskPrefix_involutive mask u k le_rfl y]

/-- Uniform-length secure index code (`t = fun _ : Fin n ↦ k`) induced by a surjective encoder
`f : MsgSpace (fun _ : Fin n ↦ k) → Fin M`. -/
def uniformBitCode {n m k M : ℕ} (P : SecureIndexCodingProblem n m) (hM : 0 < M)
    (f : MsgSpace (fun _ : Fin n ↦ k) → Fin M) (hf : Function.Surjective f) :
    SecureIndexCode P where
  t := tUnif n k
  M := M
  hM_pos := hM
  enc := f
  enc_surjective := hf

/-- Definitional unfolding of `uniformBitCode`. -/
lemma uniformBitCode_def {n m k M : ℕ} (P : SecureIndexCodingProblem n m) (hM : 0 < M)
    (f : MsgSpace (fun _ : Fin n ↦ k) → Fin M) (hf : Function.Surjective f) :
    uniformBitCode P hM f hf =
      { t := fun _ : Fin n ↦ k, M := M, hM_pos := hM, enc := f, enc_surjective := hf } := by rfl

/-- Code rate of `uniformBitCode` with `M = 2 ^ r` (`0 < r`) equals `(k : ℝ) / (r : ℝ)`. -/
lemma uniformBitCode_codeRate_two_pow {n m k r : ℕ} (P : SecureIndexCodingProblem n m)
    (hr : 0 < r) (f : MsgSpace (fun _ : Fin n ↦ k) → Fin (2 ^ r))
    (hf : Function.Surjective f) (i : Fin n) :
    (uniformBitCode P (by positivity) f hf).codeRate i = (k : ℝ) / (r : ℝ) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  rw [(uniformBitCode P (by positivity) f hf).codeRate_apply, uniformBitCode_def]
  dsimp only
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  field_simp

/-- Deterministic-decoding and bit-mask-invariance criterion for `IsValidSecureCode` on
`uniformBitCode`. -/
theorem isValidSecureCode_uniformBitCode {n m k M : ℕ} {P : SecureIndexCodingProblem n m}
    (hM : 0 < M) (f : MsgSpace (fun _ : Fin n ↦ k) → Fin M) (hf : Function.Surjective f)
    (hdec : ∀ i : Fin m, ∀ x₁ x₂ : MsgSpace (fun _ : Fin n ↦ k), f x₁ = f x₂ →
      (∀ s ∈ P.side i, x₁ s = x₂ s) → ∀ s ∈ P.req i, x₁ s = x₂ s)
    (hsec : ∀ i : Fin m, ∀ j ∈ P.prohib i, ∀ b : Fin k, ∃ mask : MsgSpace (fun _ : Fin n ↦ k),
      (∀ q : Fin k, mask j q = decide (q = b)) ∧
      (∀ s ∈ P.side i, ∀ q : Fin k, mask s q = false) ∧
      (∀ x : MsgSpace (fun _ : Fin n ↦ k),
        f (fun s q ↦ bne (x s q) (mask s q)) = f x)) :
    IsValidSecureCode (uniformBitCode P hM f hf) := by
  let c : SecureIndexCode P :=
    { t := tUnif n k, M := M, hM_pos := hM, enc := f, enc_surjective := hf }
  rw [uniformBitCode_def P hM f hf, isValidSecureCode_iff_decoders]
  refine ⟨fun i ↦ ?_, fun i j hj ↦ ?_⟩
  · classical
    let V : MsgSpace c.t → Fin c.M × (∀ s : P.side i, Fin (c.t s) → Bool) :=
      fun x ↦ (c.enc x, msgSubset c.t (P.side i) x)
    refine ⟨fun v ↦ if h : ∃ x, V x = v then msgSubset c.t (P.req i) h.choose
      else fun _ _ ↦ false, fun x ↦ ?_⟩
    dsimp only; split_ifs with h
    · have hx₀ := h.choose_spec; funext ⟨s, hs⟩ q
      simp only [msgSubset_apply]
      have hreq_eq := hdec i h.choose x (congrArg Prod.fst hx₀) (fun a ha ↦ funext fun r ↦ by
        have ha_eq := congrFun (congrArg Prod.snd hx₀) ⟨a, ha⟩
        dsimp only [V] at ha_eq; simp only [msgSubset_apply] at ha_eq; exact congrFun ha_eq r)
        s hs
      exact congrFun hreq_eq q
    · exact absurd ⟨x, rfl⟩ h
  · classical
    have hj_ns : j ∉ P.side i :=
      Finset.disjoint_left.mp (P.disjoint_interf_side i) (P.prohib_subset_interf_set i hj)
    let mask : Fin k → MsgSpace (tUnif n k) := fun b ↦ (hsec i j hj b).choose
    have hmask_j : ∀ b q : Fin k, mask b j q = decide (q = b) :=
      fun b ↦ (hsec i j hj b).choose_spec.1
    have hmask_side : ∀ (b : Fin k), ∀ s ∈ P.side i, ∀ q : Fin k, mask b s q = false :=
      fun b ↦ (hsec i j hj b).choose_spec.2.1
    have hmask_f : ∀ (b : Fin k) (x : MsgSpace (tUnif n k)), f (xorMsg x (mask b)) = f x :=
      fun b ↦ (hsec i j hj b).choose_spec.2.2
    let e := multiBitFlipEquiv (j := j) mask hmask_j
    have : Nonempty { y : MsgSpace (tUnif n k) // ∀ q : Fin k, y j q = false } :=
      ⟨⟨fun _ _ ↦ false, fun _ ↦ rfl⟩⟩
    have hprod := uniformFintype_map_prod_equiv e
    rw [← unifMsgMeasure_def] at hprod
    let f₁ : MsgSpace c.t → (Fin k → Bool) := fun x ↦ (e x).1
    let f₂ : MsgSpace c.t → { y : MsgSpace (tUnif n k) // ∀ q : Fin k, y j q = false } :=
      fun x ↦ (e x).2
    have hind12 : f₁ ⟂ᵢ[unifMsgMeasure c.t] f₂ := by
      rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_of_finite f₁).aemeasurable
        (measurable_of_finite f₂).aemeasurable]
      have hfst : (unifMsgMeasure c.t).map f₁ = ((unifMsgMeasure c.t).map e).fst := by
        rw [Measure.fst, Measure.map_map measurable_fst (measurable_of_finite e)]; rfl
      have hsnd : (unifMsgMeasure c.t).map f₂ = ((unifMsgMeasure c.t).map e).snd := by
        rw [Measure.snd, Measure.map_map measurable_snd (measurable_of_finite e)]; rfl
      rw [show (unifMsgMeasure c.t).map (fun x ↦ (f₁ x, f₂ x)) = (unifMsgMeasure c.t).map e
        from rfl, hfst, hsnd, hprod, Measure.fst_prod, Measure.snd_prod]
    let V : MsgSpace c.t → Fin c.M × (∀ s : P.side i, Fin (c.t s) → Bool) :=
      fun x ↦ (c.enc x, msgSubset c.t (P.side i) x)
    have hf_inv : ∀ (r : ℕ) (hr : r ≤ k) (u : Fin k → Bool) (x : MsgSpace (tUnif n k)),
        f (applyMaskPrefix mask r hr u x) = f x := by
      intro r hr u x; induction r with
      | zero => rfl
      | succ r ih =>
          dsimp only [applyMaskPrefix]; split_ifs
          · exact (hmask_f _ _).trans (ih _)
          · exact ih _
    have hside_inv : ∀ (r : ℕ) (hr : r ≤ k) (u : Fin k → Bool) (x : MsgSpace (tUnif n k))
        {s : Fin n}, s ∈ P.side i → applyMaskPrefix mask r hr u x s = x s := by
      intro r hr u x s hs; induction r with
      | zero => rfl
      | succ r ih =>
          dsimp only [applyMaskPrefix]; split_ifs
          · funext q; dsimp [xorMsg]; rw [hmask_side _ s hs q, Bool.bne_false, ih _]
          · exact ih _
    have hV_eq : V = (fun y ↦ V y.1) ∘ f₂ := by
      funext x; dsimp only [Function.comp_apply, f₂, e, multiBitFlipEquiv, V]
      refine Prod.ext (hf_inv k le_rfl (x j) x).symm (funext fun ⟨s, hs⟩ ↦ ?_)
      simp only [msgSubset_apply]; exact (hside_inv k le_rfl (x j) x hs).symm
    have hindUV : (fun x : MsgSpace c.t ↦ x j) ⟂ᵢ[unifMsgMeasure c.t] V := by
      rw [show (fun x : MsgSpace c.t ↦ x j) = id ∘ f₁ from rfl, hV_eq]
      exact hind12.comp measurable_id (measurable_of_finite _)
    have hXj : AEMeasurable (fun x : MsgSpace c.t ↦ x j) (unifMsgMeasure c.t) :=
      (measurable_of_finite _).aemeasurable
    have hY : AEMeasurable c.enc (unifMsgMeasure c.t) := (measurable_of_finite c.enc).aemeasurable
    have hXA := aemeasurable_msgSubset c.t (P.side i)
    rw [condMutualInfoRVReal_eq_cond_sub hXj hY hXA, condEntropyRVReal_coord_msgSubset c.t hj_ns,
      (condEntropyRVReal_eq_shannonEntropyRVReal_iff hXj (hY.prodMk hXA)).mpr hindUV,
      shannonEntropyRVReal_coord c.t j, sub_self]

/-- Uniform-length secure index code (`t = fun _ : Fin n ↦ k`, `M = 2 ^ r`) induced by a
surjective bit-vector encoder `rawEnc : MsgSpace (fun _ : Fin n ↦ k) → (Fin r → Bool)`. -/
noncomputable def uniformBitVecCode {n m k r : ℕ} (P : SecureIndexCodingProblem n m)
    (rawEnc : MsgSpace (fun _ : Fin n ↦ k) → (Fin r → Bool))
    (hsurj : Function.Surjective rawEnc) : SecureIndexCode P :=
  let e : (Fin r → Bool) ≃ Fin (2 ^ r) :=
    (Fintype.equivFin (Fin r → Bool)).trans (finCongr (by simp))
  uniformBitCode P (by positivity) (e ∘ rawEnc) (e.surjective.comp hsurj)

/-- Code rate of `uniformBitVecCode` (`0 < r`) equals `(k : ℝ) / (r : ℝ)`. -/
lemma uniformBitVecCode_codeRate {n m k r : ℕ} (P : SecureIndexCodingProblem n m) (hr : 0 < r)
    (rawEnc : MsgSpace (fun _ : Fin n ↦ k) → (Fin r → Bool))
    (hsurj : Function.Surjective rawEnc) (i : Fin n) :
    (uniformBitVecCode P rawEnc hsurj).codeRate i = (k : ℝ) / (r : ℝ) :=
  uniformBitCode_codeRate_two_pow P hr _ _ i

/-- Validity criterion for `uniformBitVecCode`. -/
theorem isValidSecureCode_uniformBitVecCode {n m k r : ℕ} {P : SecureIndexCodingProblem n m}
    (rawEnc : MsgSpace (fun _ : Fin n ↦ k) → (Fin r → Bool))
    (hsurj : Function.Surjective rawEnc)
    (hdec : ∀ i : Fin m, ∀ x₁ x₂ : MsgSpace (fun _ : Fin n ↦ k), rawEnc x₁ = rawEnc x₂ →
      (∀ s ∈ P.side i, x₁ s = x₂ s) → ∀ s ∈ P.req i, x₁ s = x₂ s)
    (hsec : ∀ i : Fin m, ∀ j ∈ P.prohib i, ∀ b : Fin k, ∃ mask : MsgSpace (fun _ : Fin n ↦ k),
      (∀ q : Fin k, mask j q = decide (q = b)) ∧
      (∀ s ∈ P.side i, ∀ q : Fin k, mask s q = false) ∧
      (∀ x : MsgSpace (fun _ : Fin n ↦ k),
        rawEnc (fun s q ↦ bne (x s q) (mask s q)) = rawEnc x)) :
    IsValidSecureCode (uniformBitVecCode P rawEnc hsurj) := by
  let e : (Fin r → Bool) ≃ Fin (2 ^ r) :=
    (Fintype.equivFin (Fin r → Bool)).trans (finCongr (by simp))
  refine isValidSecureCode_uniformBitCode (by positivity) (e ∘ rawEnc) (e.surjective.comp hsurj)
    (fun i x₁ x₂ heq ↦ hdec i x₁ x₂ (e.injective heq)) fun i j hj b ↦ ?_
  obtain ⟨mask, hm1, hm2, hm3⟩ := hsec i j hj b
  exact ⟨mask, hm1, hm2, fun x ↦ congrArg e (hm3 x)⟩

/-- Canonical two-bit encoding `(b₀, b₁) ↦ 2 * b₀ + b₁ ∈ Fin 4`. -/
def encodeBoolPair (b₀ b₁ : Bool) : Fin 4 :=
  ⟨2 * b₀.toNat + b₁.toNat, by cases b₀ <;> cases b₁ <;> decide⟩
/-- Definitional unfolding of `encodeBoolPair`. -/
lemma encodeBoolPair_def (b₀ b₁ : Bool) : encodeBoolPair b₀ b₁ =
    ⟨2 * b₀.toNat + b₁.toNat, by cases b₀ <;> cases b₁ <;> decide⟩ := by rfl
/-- Surjectivity of `encodeBoolPair`. -/
lemma encodeBoolPair_surj (y : Fin 4) : ∃ b₀ b₁ : Bool, encodeBoolPair b₀ b₁ = y := by
  have h : ∃ b₀ b₁ : Bool,
      (⟨2 * b₀.toNat + b₁.toNat, by cases b₀ <;> cases b₁ <;> decide⟩ : Fin 4) = y := by
    revert y; decide
  simpa [encodeBoolPair_def] using h
/-- Injectivity of `encodeBoolPair`. -/
lemma encodeBoolPair_inj {a₀ a₁ b₀ b₁ : Bool}
    (h : encodeBoolPair a₀ a₁ = encodeBoolPair b₀ b₁) : a₀ = b₀ ∧ a₁ = b₁ := by
  rw [encodeBoolPair_def, encodeBoolPair_def] at h; revert a₀ a₁ b₀ b₁ h; decide

/-- Unit-length secure index code (`t = fun _ : Fin n ↦ 1`) induced by a surjective binary
encoder. -/
def unitBitCode {n m M : ℕ} (P : SecureIndexCodingProblem n m) (hM : 0 < M)
    (f : (Fin n → Bool) → Fin M) (hf : Function.Surjective f) : SecureIndexCode P :=
  uniformBitCode (k := 1) P hM (fun x : MsgSpace (fun _ : Fin n ↦ 1) ↦ f fun s ↦ x s 0)
    (fun y ↦ let ⟨b, hb⟩ := hf y; ⟨fun s _ ↦ b s, hb⟩)
/-- Definitional unfolding of `unitBitCode`. -/
lemma unitBitCode_def {n m M : ℕ} (P : SecureIndexCodingProblem n m) (hM : 0 < M)
    (f : (Fin n → Bool) → Fin M) (hf : Function.Surjective f) : unitBitCode P hM f hf =
      { t := fun _ : Fin n ↦ 1, M := M, hM_pos := hM, enc := fun x ↦ f (fun i ↦ x i 0)
        enc_surjective := fun y ↦ let ⟨b, hb⟩ := hf y; ⟨fun i _ ↦ b i, hb⟩ } := by rfl
/-- Code rate of `unitBitCode` with `M = 4` equals `1 / 2`. -/
lemma unitBitCode_codeRate_four {n m : ℕ} (P : SecureIndexCodingProblem n m) (hM : 0 < 4)
    (f : (Fin n → Bool) → Fin 4) (hf : Function.Surjective f) (i : Fin n) :
    (unitBitCode P hM f hf).codeRate i = 1 / 2 := by
  change (uniformBitCode (k := 1) (M := 2 ^ 2) P hM
    (fun x : MsgSpace (fun _ : Fin n ↦ 1) ↦ f fun s ↦ x s 0)
    (fun y ↦ let ⟨b, hb⟩ := hf y; ⟨fun s _ ↦ b s, hb⟩)).codeRate i = 1 / 2
  simpa using uniformBitCode_codeRate_two_pow (k := 1) (r := 2) P (by decide)
    (fun x : MsgSpace (fun _ : Fin n ↦ 1) ↦ f fun s ↦ x s 0)
    (fun y ↦ let ⟨b, hb⟩ := hf y; ⟨fun s _ ↦ b s, hb⟩) i
/-- Code rate of `unitBitCode` with `M = 2` equals `1`. -/
lemma unitBitCode_codeRate_two {n m : ℕ} (P : SecureIndexCodingProblem n m) (hM : 0 < 2)
    (f : (Fin n → Bool) → Fin 2) (hf : Function.Surjective f) (i : Fin n) :
    (unitBitCode P hM f hf).codeRate i = 1 := by
  change (uniformBitCode (k := 1) (M := 2 ^ 1) P hM
    (fun x : MsgSpace (fun _ : Fin n ↦ 1) ↦ f fun s ↦ x s 0)
    (fun y ↦ let ⟨b, hb⟩ := hf y; ⟨fun s _ ↦ b s, hb⟩)).codeRate i = 1
  simpa using uniformBitCode_codeRate_two_pow (k := 1) (r := 1) P (by decide)
    (fun x : MsgSpace (fun _ : Fin n ↦ 1) ↦ f fun s ↦ x s 0)
    (fun y ↦ let ⟨b, hb⟩ := hf y; ⟨fun s _ ↦ b s, hb⟩) i

/-- Deterministic-decoding and subset bit-flip criterion for `IsValidSecureCode` on
`unitBitCode`. -/
theorem isValidSecureCode_unitBitCode {n m M : ℕ} {P : SecureIndexCodingProblem n m} (hM : 0 < M)
    (f : (Fin n → Bool) → Fin M) (hf : Function.Surjective f)
    (hdec : ∀ i : Fin m, ∀ b₁ b₂ : Fin n → Bool, f b₁ = f b₂ →
      (∀ k ∈ P.side i, b₁ k = b₂ k) → ∀ k ∈ P.req i, b₁ k = b₂ k)
    (hsec : ∀ i : Fin m, ∀ j ∈ P.prohib i, ∃ S : Finset (Fin n), j ∈ S ∧ Disjoint S (P.side i) ∧
      ∀ b : Fin n → Bool, f (fun k ↦ if k ∈ S then !(b k) else b k) = f b) :
    IsValidSecureCode (unitBitCode P hM f hf) := by
  change IsValidSecureCode (uniformBitCode (k := 1) P hM
    (fun x : MsgSpace (fun _ : Fin n ↦ 1) ↦ f fun s ↦ x s 0)
    (fun y ↦ let ⟨b, hb⟩ := hf y; ⟨fun s _ ↦ b s, hb⟩))
  refine isValidSecureCode_uniformBitCode (k := 1) hM
    (fun x : MsgSpace (fun _ : Fin n ↦ 1) ↦ f fun i ↦ x i 0)
    (fun y ↦ let ⟨b, hb⟩ := hf y; ⟨fun i _ ↦ b i, hb⟩) (fun i x₁ x₂ heq' hside s hs ↦ ?_)
    fun i j hj b ↦ ?_
  · funext q; obtain rfl : q = 0 := Fin.ext (Nat.lt_one_iff.mp q.2)
    exact hdec i (fun a ↦ x₁ a 0) (fun a ↦ x₂ a 0) heq'
      (fun a ha ↦ congrFun (hside a ha) 0) s hs
  · obtain rfl : b = 0 := Fin.ext (Nat.lt_one_iff.mp b.2)
    obtain ⟨S, hjS, hdisj, hfS⟩ := hsec i j hj
    refine ⟨fun s _ ↦ decide (s ∈ S), fun q ↦ ?_, fun s hs _ ↦ ?_, fun x ↦ ?_⟩
    · obtain rfl : q = 0 := Fin.ext (Nat.lt_one_iff.mp q.2); simp [hjS]
    · simp [Finset.disjoint_right.mp hdisj hs]
    · convert hfS (fun s ↦ x s 0) using 2; funext s
      by_cases hsS : s ∈ S <;> simp [hsS]

end UniformBitCodes

section ToyExample

/-- Four-message, four-party toy example with three legitimate receivers and one eavesdropper:
`({0}|{3},{1,2}), ({1}|{2},{0,3}), ({2,3}|{0,1},∅), (∅|{0,3},{1,2})`. -/
def toyExampleProblem : SecureIndexCodingProblem 4 4 where
  side := ![{3}, {2}, {0, 1}, {0, 3}]
  req := ![{0}, {1}, {2, 3}, ∅]
  prohib := ![{1, 2}, {0, 3}, ∅, {1, 2}]
  disjoint_req_side := fun i ↦ by fin_cases i <;> decide
  prohib_subset_interf := fun i ↦ by fin_cases i <;> decide
/-- Definitional unfolding of `toyExampleProblem`. -/
lemma toyExampleProblem_def :
    toyExampleProblem =
      { side := ![{3}, {2}, {0, 1}, {0, 3}], req := ![{0}, {1}, {2, 3}, ∅]
        prohib := ![{1, 2}, {0, 3}, ∅, {1, 2}]
        disjoint_req_side := fun i ↦ by fin_cases i <;> decide
        prohib_subset_interf := fun i ↦ by fin_cases i <;> decide } := by rfl
/-- Side information sets of `toyExampleProblem`. -/
@[simp] lemma toyExampleProblem_side (i : Fin 4) :
    toyExampleProblem.side i = ![{3}, {2}, {0, 1}, {0, 3}] i := by rfl
/-- Requested message sets of `toyExampleProblem`. -/
@[simp] lemma toyExampleProblem_req (i : Fin 4) :
    toyExampleProblem.req i = ![{0}, {1}, {2, 3}, ∅] i := by rfl
/-- Prohibited message sets of `toyExampleProblem`. -/
@[simp] lemma toyExampleProblem_prohib (i : Fin 4) :
    toyExampleProblem.prohib i = ![{1, 2}, {0, 3}, ∅, {1, 2}] i := by rfl
/-- `toyExampleProblem` has legitimate receivers. -/
theorem toyExampleProblem_hasLegitReceiver : toyExampleProblem.HasLegitReceiver :=
  toyExampleProblem.hasLegitReceiver_iff.mpr ⟨0, 0, by simp⟩
/-- `toyExampleProblem` has nontrivial security constraints (`¬ IsNonSecure`). -/
theorem not_isNonSecure_toyExampleProblem : ¬ toyExampleProblem.IsNonSecure := by
  intro h; have h0 : ({1, 2} : Finset (Fin 4)) = ∅ := (toyExampleProblem.isNonSecure_iff.mp h) 0
  exact absurd (Finset.mem_insert_self 1 {2}) (h0 ▸ Finset.notMem_empty 1)

/-- Explicit two-bit linear secure index code `Y = (X_0 ⊕ X_3, X_1 ⊕ X_2)` achieving symmetric
rate `1 / 2` on `toyExampleProblem`. -/
def toyExampleCode : SecureIndexCode toyExampleProblem :=
  unitBitCode toyExampleProblem (by decide)
    (fun b ↦ encodeBoolPair (bne (b 0) (b 3)) (bne (b 1) (b 2))) fun y ↦
      let ⟨b₀, b₁, hy⟩ := encodeBoolPair_surj y
      ⟨fun i ↦ if i = 0 then b₀ else if i = 1 then b₁ else false, by simpa using hy⟩

/-- Definitional unfolding of `toyExampleCode`. -/
lemma toyExampleCode_def : toyExampleCode =
    unitBitCode toyExampleProblem (by decide)
      (fun b ↦ encodeBoolPair (bne (b 0) (b 3)) (bne (b 1) (b 2))) fun y ↦
        let ⟨b₀, b₁, hy⟩ := encodeBoolPair_surj y
        ⟨fun i ↦ if i = 0 then b₀ else if i = 1 then b₁ else false, by simpa using hy⟩ := by rfl

private lemma bne_cancel_right {a₁ a₂ b₁ b₂ : Bool} (h : bne a₁ b₁ = bne a₂ b₂) (hb : b₁ = b₂) :
    a₁ = a₂ := by subst hb; cases a₁ <;> cases a₂ <;> cases b₁ <;> simp_all
private lemma bne_cancel_left {a₁ a₂ b₁ b₂ : Bool} (h : bne a₁ b₁ = bne a₂ b₂) (ha : a₁ = a₂) :
    b₁ = b₂ := by subst ha; cases a₁ <;> cases b₁ <;> cases b₂ <;> simp_all

/-- `toyExampleCode` is a valid secure index code on `toyExampleProblem`. -/
theorem toyExampleCode_valid : IsValidSecureCode toyExampleCode := by
  rw [toyExampleCode_def]
  refine isValidSecureCode_unitBitCode (by decide) _ _ (fun i b₁ b₂ henc hside k hk ↦ ?_)
    fun i j hj ↦ ?_
  · obtain ⟨h03, h12⟩ := encodeBoolPair_inj henc; fin_cases i
    · obtain rfl : k = 0 := by simpa using hk
      exact bne_cancel_right h03 (hside 3 (by simp))
    · obtain rfl : k = 1 := by simpa using hk
      exact bne_cancel_right h12 (hside 2 (by simp))
    · rcases (by simpa using hk : k = 2 ∨ k = 3) with rfl | rfl
      · exact bne_cancel_left h12 (hside 1 (by simp))
      · exact bne_cancel_left h03 (hside 0 (by simp))
    · simp at hk
  · fin_cases i
    · have hj' : j = 1 ∨ j = 2 := by simpa using hj
      exact ⟨{1, 2}, by rcases hj' with rfl | rfl <;> decide, by simp, fun _ ↦ by simp⟩
    · have hj' : j = 0 ∨ j = 3 := by simpa using hj
      exact ⟨{0, 3}, by rcases hj' with rfl | rfl <;> decide, by simp, fun _ ↦ by simp⟩
    · simp at hj
    · have hj' : j = 1 ∨ j = 2 := by simpa using hj
      exact ⟨{1, 2}, by rcases hj' with rfl | rfl <;> decide, by simp, fun _ ↦ by simp⟩

/-- Symmetric rate `1 / 2` is securely achievable on `toyExampleProblem`. -/
theorem toyExampleProblem_isSymmAchievable_half :
    IsSymmAchievable toyExampleProblem (1 / 2) :=
  (isSymmAchievable_iff _ _).mpr ((isAchievableRateTuple_iff _ _).mpr
    ⟨toyExampleCode, toyExampleCode_valid,
      fun i ↦ by rw [toyExampleCode_def]; exact (unitBitCode_codeRate_four _ _ _ _ i).symm⟩)

/-- `toyExampleProblem` is feasible (`0 < symmetricCapacity toyExampleProblem`). -/
theorem toyExampleProblem_isFeasible : IsFeasible toyExampleProblem :=
  (isFeasible_iff_exists_pos _ toyExampleProblem_hasLegitReceiver).mpr
    ⟨1 / 2, by norm_num, toyExampleProblem_isSymmAchievable_half⟩

end ToyExample

end Papers.arxiv_2105_07211

end
