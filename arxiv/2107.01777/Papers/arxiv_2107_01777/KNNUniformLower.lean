module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank Singh, Justin Khim, "Optimal
   Binary Classification Beyond Accuracy", arXiv:2107.01777, https://arxiv.org/abs/2107.01777.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Papers.arxiv_2107_01777.BumpGrid

import PaperLib.Statistics.HighDimensional.MetricFano

/-!
# Minimax Uniform Error Lower Bound and Fano's Lemma

Formalization of the minimax lower bound on uniform ($\ell_\infty$) estimation of $(\alpha, L)$-
Hölder regression functions under uniform class imbalance (UCI) of degree $r \in (0, 1]$ on
$[0, 1]^d$ from Singh and Khim (*Optimal Binary Classification Beyond Accuracy*,
`arXiv:2107.01777`, Theorem `theorem:UniformErrorLowerBound` and Appendix
`app:knn_lower_bound_proofs`), building on the bump grid, joint law, and KL divergence bounds in
`Papers.arxiv_2107_01777.BumpGrid`.

## Main declarations

- `tsybakov_fano_counterexample`: counterexample on a genuine `Bool` Bernoulli family to the
  literal non-pairwise statement of `thm:tsybakov_fano` (`appendix.tex:789-800`), where the
  supremum risk over `P ∈ insert P₀ T` is at most `1 / 10 < 1 / 8`.
- `tsybakov_fano_exists`, `tsybakov_fano`: sharp repaired Fano's lemma requiring pairwise
  `2 * s`-separation across `Option (Fin M)` and `2 ≤ M`.
- `cubeSupEDist`, `holderRegClass`, `uniformLowerConst`, `uniformLowerConst_pos`,
  `uniform_error_lower_bound_exists`, `uniform_error_lower_bound`,
  `uniform_error_lower_bound_real`, `uniform_error_lower_bound_nonvacuous`: main minimax lower
  bound (`theorem:UniformErrorLowerBound`) with explicit positive constant depending only on
  `α, L, d`, real-valued supremum corollary for bounded estimators, and non-vacuity witness.

## Source correspondence

- `tsybakov_fano_counterexample`, `tsybakov_fano_exists`, `tsybakov_fano`: `appendix.tex`
  Lemma `thm:tsybakov_fano` (lines 789–800).
- `uniform_error_lower_bound_exists`, `uniform_error_lower_bound`: `main.tex`
  Theorem `theorem:UniformErrorLowerBound` (lines 535–541) and `appendix.tex` lines 856–862.

## Formalization Notes

- `appendix.tex:789-800` (`thm:tsybakov_fano`): the stated simplified Fano lemma omits pairwise
  separation across `T ∪ {P₀}` and `|T| ≥ 2`, using only `(1 / 2) inf_{P ∈ T} ρ(P, P₀)`. Disproved
  by `tsybakov_fano_counterexample` on a `Bool` Bernoulli family; repaired in `tsybakov_fano`.
-/

public section

namespace Papers.arxiv_2107_01777

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped NNReal ENNReal BigOperators

/-! ### Section 1: Fano's Lemma — Erratum #6 Counterexample and Sharp Repair -/

section FanoLemma

/-- Counterexample to the literal non-pairwise Fano statement in `appendix.tex:789-800`
(`thm:tsybakov_fano`): on `Bool` equipped with the genuine metric
`ρ(P, Q) = |P.real {true} - Q.real {true}|` (total-variation distance on probability measures),
`P₀ = Ber(1/10)` and `T = {Ber(9/10 + j / (100 * 2^64)) : j < 2^64}` satisfy
`klDiv P P₀ ≤ log |T| / 16` and `ρ P P₀ ≥ 4 / 5` for all `P ∈ T`, yet the 1-sample estimator
`hatP b = if b then Ber(9/10) else P₀` achieves error probability `≤ 1 / 10 < 1 / 8` for every
`P ∈ insert P₀ T`. -/
theorem tsybakov_fano_counterexample :
    let ρ : Measure Bool → Measure Bool → ℝ := fun P Q => |P.real {true} - Q.real {true}|
    ∃ (P₀ : Measure Bool) (T : Finset (Measure Bool)) (hatP : Bool → Measure Bool),
      IsProbabilityMeasure P₀ ∧
      (∀ P ∈ T, IsProbabilityMeasure P) ∧
      2 ≤ T.card ∧ P₀ ∉ T ∧
      (∀ P Q, ρ P Q = ρ Q P) ∧
      (∀ P Q R, ρ P R ≤ ρ P Q + ρ Q R) ∧
      (∀ P Q, IsProbabilityMeasure P → IsProbabilityMeasure Q → (ρ P Q = 0 ↔ P = Q)) ∧
      (∀ P ∈ T, klDiv P P₀ ≤ ENNReal.ofReal (Real.log T.card / 16)) ∧
      Measurable hatP ∧
      (∀ b, hatP b ∈ insert P₀ (T : Set (Measure Bool))) ∧
      (4 / 5 : ℝ) ≤ ⨅ P : T, ρ P.1 P₀ ∧
      (∀ P ∈ insert P₀ (T : Set (Measure Bool)),
        P.real {b : Bool | (1 / 2) * (⨅ Q : T, ρ Q.1 P₀) ≤ ρ P (hatP b)} ≤ 1 / 10) ∧
      (⨆ P : ↥(insert P₀ (T : Set (Measure Bool))),
        P.1.real {b : Bool | (1 / 2) * (⨅ Q : T, ρ Q.1 P₀) ≤ ρ P.1 (hatP b)}) < 1 / 8 := by
  classical
  intro ρ
  let M : ℕ := 2 ^ 64
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hdiv_lt (j : Fin M) : (j : ℝ) / (100 * (M : ℝ)) < 1 / 100 := by
    have hj_lt : (j : ℝ) < (M : ℝ) := by exact_mod_cast j.isLt
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hdiv_nn (j : Fin M) : (0 : ℝ) ≤ (j : ℝ) / (100 * (M : ℝ)) := by positivity
  let p₀ : unitInterval := ⟨1 / 10, by norm_num, by norm_num⟩
  let P₀ : Measure Bool := bernoulliMeasure true false p₀
  let p (j : Fin M) : unitInterval :=
    ⟨9 / 10 + (j : ℝ) / (100 * (M : ℝ)), by linarith [hdiv_nn j], by linarith [hdiv_lt j]⟩
  let P_fam (j : Fin M) : Measure Bool := bernoulliMeasure true false (p j)
  have hP0_true : P₀.real {true} = 1 / 10 :=
    bernoulliMeasure_real_apply_of_mem_of_notMem p₀ (measurableSet_singleton true) rfl (by simp)
  have hP_true (j : Fin M) : (P_fam j).real {true} = (p j : ℝ) :=
    bernoulliMeasure_real_apply_of_mem_of_notMem (p j) (measurableSet_singleton true) rfl (by simp)
  have hP_false (j : Fin M) : (P_fam j).real {false} = 1 - (p j : ℝ) :=
    bernoulliMeasure_real_apply_of_notMem_of_mem (p j) (measurableSet_singleton false) (by simp) rfl
  have hP_inj : Function.Injective P_fam := by
    intro j k heq
    have h1 := congrArg (fun μ : Measure Bool => μ.real {true}) heq
    rw [hP_true j, hP_true k] at h1
    have h2 : (j : ℝ) / (100 * (M : ℝ)) = (k : ℝ) / (100 * (M : ℝ)) := by
      dsimp [p] at h1; linarith
    exact Fin.ext (Nat.cast_injective
      ((div_left_inj₀ (by positivity : (100 * (M : ℝ)) ≠ 0)).mp h2))
  let T : Finset (Measure Bool) := Finset.univ.image P_fam
  have hTcard : T.card = M := by
    rw [Finset.card_image_of_injective _ hP_inj, Finset.card_univ, Fintype.card_fin]
  have hP0_notMem : P₀ ∉ T := by
    intro hmem
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    have h1 := congrArg (fun μ : Measure Bool => μ.real {true}) hj
    rw [hP_true j, hP0_true] at h1
    dsimp [p] at h1; linarith [hdiv_nn j]
  let j₀ : Fin M := ⟨0, by positivity⟩
  let hatP : Bool → Measure Bool := fun b => if b then P_fam j₀ else P₀
  have hinf_ge : (4 / 5 : ℝ) ≤ ⨅ P : T, ρ P.1 P₀ := by
    have : Nonempty T := (Finset.card_pos.mp (by rw [hTcard]; positivity)).to_subtype
    refine le_ciInf fun ⟨Q, hQ⟩ => ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hQ
    dsimp [ρ]; rw [hP_true j, hP0_true]; dsimp [p]
    rw [abs_of_nonneg (by linarith [hdiv_nn j])]; linarith [hdiv_nn j]
  have herr : ∀ P ∈ insert P₀ (T : Set (Measure Bool)),
      P.real {b : Bool | (1 / 2) * (⨅ Q : T, ρ Q.1 P₀) ≤ ρ P (hatP b)} ≤ 1 / 10 := by
    intro P hP
    rcases Set.mem_insert_iff.mp hP with rfl | hPT
    · have hsub : {b : Bool | (1 / 2) * (⨅ Q : T, ρ Q.1 P₀) ≤ ρ P₀ (hatP b)} ⊆ {true} := by
        intro b hb
        cases b
        · simp only [Set.mem_ofPred_eq, hatP, Bool.false_eq_true, ↓reduceIte, ρ, sub_self,
            abs_zero] at hb
          linarith
        · rfl
      exact (measureReal_mono hsub).trans_eq hP0_true
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hPT)
      have hsub : {b : Bool | (1 / 2) * (⨅ Q : T, ρ Q.1 P₀) ≤ ρ (P_fam j) (hatP b)} ⊆
          {false} := by
        intro b hb
        cases b
        · rfl
        · simp only [Set.mem_ofPred_eq, hatP, ↓reduceIte, ρ] at hb
          rw [hP_true j, hP_true j₀] at hb; dsimp [p, j₀] at hb
          have habs : |(9 / 10 + (j : ℝ) / (100 * (M : ℝ))) - (9 / 10 + (0 : ℕ) / (100 * (M : ℝ)))|
              = (j : ℝ) / (100 * (M : ℝ)) := by
            rw [Nat.cast_zero, zero_div, add_zero, add_sub_cancel_left, abs_of_nonneg (hdiv_nn j)]
          rw [habs] at hb; linarith [hdiv_lt j]
      refine (measureReal_mono hsub).trans ?_
      rw [hP_false j]; dsimp [p]; linarith [hdiv_nn j]
  refine ⟨P₀, T, hatP, inferInstance, ?_, by rw [hTcard]; norm_num [M], hP0_notMem,
    fun P Q => abs_sub_comm _ _, fun P Q R => abs_sub_le _ _ _, ?_, ?_, Measurable.of_discrete, ?_,
    hinf_ge, herr, ?_⟩
  · intro P hP
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hP
    infer_instance
  · intro P Q hP hQ
    refine ⟨fun h0 => ?_, fun h => by subst h; simp [ρ]⟩
    have htr : P.real {true} = Q.real {true} := sub_eq_zero.mp (abs_eq_zero.mp h0)
    have hfl : P.real {false} = Q.real {false} := by
      have hcomp : ({false} : Set Bool) = {true}ᶜ := by ext b; cases b <;> simp
      rw [hcomp, probReal_compl_eq_one_sub (measurableSet_singleton true),
        probReal_compl_eq_one_sub (measurableSet_singleton true), htr]
    refine Measure.ext_of_singleton fun b => ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top P {b}),
      ← ENNReal.ofReal_toReal (measure_ne_top Q {b}), ← measureReal_def, ← measureReal_def]
    cases b <;> simp [htr, hfl]
  · intro P hP
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hP
    dsimp only [P_fam, P₀]
    rw [← binaryKL_def, binaryKL_of_pos_of_lt_one (p j) (by norm_num [p₀]) (by norm_num [p₀])]
    refine ENNReal.ofReal_le_ofReal ?_
    have hp_lo : (9 / 10 : ℝ) ≤ (p j : ℝ) := by dsimp [p]; linarith [hdiv_nn j]
    have hp_hi : (p j : ℝ) < 91 / 100 := by dsimp [p]; linarith [hdiv_lt j]
    have hterm2 : (1 - (p j : ℝ)) * Real.log ((1 - (p j : ℝ)) / (1 - (p₀ : ℝ))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith)
        (Real.log_nonpos (div_nonneg (by linarith) (by dsimp [p₀]; norm_num))
          ((div_le_one (by dsimp [p₀]; norm_num)).mpr (by dsimp [p₀]; linarith)))
    have hlog_le : Real.log ((p j : ℝ) / (p₀ : ℝ)) ≤ 4 * Real.log 2 := by
      calc Real.log ((p j : ℝ) / (p₀ : ℝ))
          ≤ Real.log ((2 : ℝ) ^ (4 : ℕ)) :=
            Real.log_le_log (by dsimp [p₀]; positivity) (by dsimp [p₀]; linarith)
        _ = 4 * Real.log 2 := by rw [Real.log_pow]; norm_num
    have hlog_nn : 0 ≤ Real.log ((p j : ℝ) / (p₀ : ℝ)) :=
      Real.log_nonneg ((one_le_div (by dsimp [p₀]; norm_num)).mpr (by dsimp [p₀]; linarith))
    have hterm1 : (p j : ℝ) * Real.log ((p j : ℝ) / (p₀ : ℝ)) ≤ 4 * Real.log 2 :=
      (mul_le_mul_of_nonneg_right (by linarith : (p j : ℝ) ≤ 1) hlog_nn).trans (by linarith)
    have hrhs : Real.log (T.card : ℝ) / 16 = 4 * Real.log 2 := by
      rw [hTcard, show (M : ℝ) = (2 : ℝ) ^ (64 : ℕ) by dsimp [M]; norm_num, Real.log_pow]
      ring
    linarith
  · intro b
    cases b
    · exact Set.mem_insert P₀ _
    · exact Set.mem_insert_of_mem _
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  · have : Nonempty ↥(insert P₀ (T : Set (Measure Bool))) := ⟨⟨P₀, Set.mem_insert P₀ _⟩⟩
    have hle : (⨆ P : ↥(insert P₀ (T : Set (Measure Bool))),
        P.1.real {b : Bool | (1 / 2) * (⨅ Q : T, ρ Q.1 P₀) ≤ ρ P.1 (hatP b)}) ≤ 1 / 10 :=
      ciSup_le fun P => herr P.1 P.2
    linarith

/-- Sharp repaired Fano's lemma (`appendix.tex:789-800`, `thm:tsybakov_fano`), existential form:
with `2 ≤ M`, pairwise `2 * s`-separation across `Option (Fin M)` under an extended semimetric `ρ`,
and `klDiv (P j) P₀ ≤ log M / 16` for all `j : Fin M`, every estimator `θhat` with measurable error
events incurs error probability at least `1 / 8` under at least one hypothesis. -/
theorem tsybakov_fano_exists {Ω Θ : Type*} [MeasurableSpace Ω] {M : ℕ} (hM : 2 ≤ M)
    (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    (P : Fin M → Measure Ω) [∀ j, IsProbabilityMeasure (P j)]
    (θ : Option (Fin M) → Θ) (ρ : Θ → Θ → ℝ≥0∞)
    (hsymm : ∀ x y, ρ x y = ρ y x) (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    {s : ℝ} (hsep : ∀ j k : Option (Fin M), j ≠ k → ENNReal.ofReal (2 * s) ≤ ρ (θ j) (θ k))
    (hkl : ∀ j : Fin M, klDiv (P j) P₀ ≤ ENNReal.ofReal (Real.log M / 16))
    (θhat : Ω → Θ)
    (hmeas : ∀ k : Option (Fin M), MeasurableSet {ω | ENNReal.ofReal s ≤ ρ (θ k) (θhat ω)}) :
    ∃ k : Option (Fin M),
      (1 / 8 : ℝ) ≤ (Option.elim' P₀ P k).real {ω | ENNReal.ofReal s ≤ ρ (θ k) (θhat ω)} := by
  let S : Finset (Option (Fin M)) := Finset.univ
  let Q : Option (Fin M) → Measure Ω := Option.elim' P₀ P
  have hQprob : ∀ k ∈ S, IsProbabilityMeasure (Q k) := fun k _ => by
    cases k <;> dsimp [Q] <;> infer_instance
  have hScard : S.card = M + 1 := by simp [S]
  have hS2 : 2 ≤ S.card := by omega
  let A : Option (Fin M) → Set Ω := fun k => {ω | ρ (θ k) (θhat ω) < ENNReal.ofReal s}
  have hBdisj := ProbabilityTheory.pairwiseDisjoint_openBall_of_symm_triangle
    (I := (S : Set (Option (Fin M)))) (θ := θ) (α := 2 * s) hsymm htri
    (fun j _ k _ hne => hsep j k hne)
  have hAdisj : (S : Set (Option (Fin M))).PairwiseDisjoint A := fun j hj k hk hne =>
    Set.disjoint_left.mpr fun ω hωj hωk =>
      Set.disjoint_left.mp (hBdisj hj hk hne)
        (by simpa [A, show (2 * s) / 2 = s by ring] using hωj)
        (by simpa [A, show (2 * s) / 2 = s by ring] using hωk)
  have hAcompl (k : Option (Fin M)) :
      A k = ({ω | ENNReal.ofReal s ≤ ρ (θ k) (θhat ω)})ᶜ := by ext ω; simp [A]
  have hAmeas : ∀ k ∈ S, MeasurableSet (A k) := fun k _ => by
    rw [hAcompl k]; exact (hmeas k).compl
  have hkl_fin : ∀ k ∈ S, klDiv (Q k) P₀ ≠ ∞ := fun k _ => by
    cases k with
    | none => simp [Q]
    | some j => exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hkl j)
  have hfano := InformationTheory.one_sub_avg_klDiv_add_log_two_div_log_le
    hS2 hAdisj hAmeas hQprob P₀ hkl_fin
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) / 16 :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))) (by norm_num)
  have hkl_le : ∀ k ∈ S, (klDiv (Q k) P₀).toReal ≤ Real.log (M : ℝ) / 16 := fun k _ => by
    cases k with
    | none => simpa [Q] using hlogM_nn
    | some j =>
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hkl j)
      rwa [ENNReal.toReal_ofReal hlogM_nn] at h1
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
  have havg_kl : (∑ k ∈ S, (klDiv (Q k) P₀).toReal) / S.card ≤ Real.log (S.card : ℝ) / 16 := by
    have hlog_mono : Real.log (M : ℝ) ≤ Real.log (S.card : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) (by rw [hScard]; push_cast; linarith)
    rw [div_le_iff₀ hcard_pos]
    calc ∑ k ∈ S, (klDiv (Q k) P₀).toReal
        ≤ ∑ _k ∈ S, (Real.log (M : ℝ) / 16) := Finset.sum_le_sum hkl_le
      _ = (S.card : ℝ) * (Real.log (M : ℝ) / 16) := by simp
      _ ≤ (S.card : ℝ) * (Real.log (S.card : ℝ) / 16) := by gcongr
      _ = Real.log (S.card : ℝ) / 16 * (S.card : ℝ) := by ring
  have hlogS_pos : 0 < Real.log (S.card : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < S.card))
  have hlog3_pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_div_log3 : Real.log 2 / Real.log 3 ≤ 2 / 3 := by
    rw [div_le_iff₀ hlog3_pos]
    have hlog := Real.log_le_log (by positivity)
      (by norm_num : (2 : ℝ) ^ (3 : ℕ) ≤ (3 : ℝ) ^ (2 : ℕ))
    rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog; linarith
  have hlog2_div_logS : Real.log 2 / Real.log (S.card : ℝ) ≤ 2 / 3 :=
    (div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) hlog3_pos
      (Real.log_le_log (by norm_num)
        (by rw [hScard]; exact_mod_cast (by omega : 3 ≤ M + 1)))).trans hlog2_div_log3
  have hlhs_ge : (1 / 8 : ℝ) ≤
      1 - (((∑ k ∈ S, (klDiv (Q k) P₀).toReal) / S.card + Real.log 2) / Real.log S.card) := by
    have hfrac : ((∑ k ∈ S, (klDiv (Q k) P₀).toReal) / S.card + Real.log 2) / Real.log S.card ≤
        1 / 16 + Real.log 2 / Real.log S.card := by
      rw [add_div]
      refine add_le_add ?_ le_rfl
      calc (∑ k ∈ S, (klDiv (Q k) P₀).toReal) / S.card / Real.log S.card
          ≤ (Real.log S.card / 16) / Real.log S.card := by gcongr
        _ = 1 / 16 := by field_simp [hlogS_pos.ne']
    linarith
  have hrhs_eq :
      1 - (∑ k ∈ S, (Q k).real (A k)) / S.card =
        (∑ k ∈ S, (Q k).real {ω | ENNReal.ofReal s ≤ ρ (θ k) (θhat ω)}) / S.card := by
    have hpt : ∀ k ∈ S, (Q k).real (A k) =
        1 - (Q k).real {ω | ENNReal.ofReal s ≤ ρ (θ k) (θhat ω)} := fun k hk => by
      have := hQprob k hk
      rw [hAcompl k, probReal_compl_eq_one_sub (hmeas k)]
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      sub_div, div_self hcard_pos.ne']
    ring
  have havg_ge : (1 / 8 : ℝ) ≤
      (∑ k ∈ S, (Q k).real {ω | ENNReal.ofReal s ≤ ρ (θ k) (θhat ω)}) / S.card := by linarith
  by_contra hno
  push Not at hno
  have hlt := Finset.sum_lt_sum_of_nonempty (⟨none, Finset.mem_univ _⟩ : S.Nonempty)
    (fun k _ => hno k)
  simp only [Finset.sum_const, nsmul_eq_mul] at hlt
  have hdiv := (div_lt_iff₀ hcard_pos).mpr (by linarith :
    ∑ k ∈ S, (Q k).real {ω | ENNReal.ofReal s ≤ ρ (θ k) (θhat ω)} < (1 / 8 : ℝ) * (S.card : ℝ))
  linarith

/-- Sharp repaired Fano's lemma (`appendix.tex:789-800`, `thm:tsybakov_fano`), supremum form. -/
theorem tsybakov_fano {Ω Θ : Type*} [MeasurableSpace Ω] {M : ℕ} (hM : 2 ≤ M)
    (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    (P : Fin M → Measure Ω) [∀ j, IsProbabilityMeasure (P j)]
    (θ : Option (Fin M) → Θ) (ρ : Θ → Θ → ℝ≥0∞)
    (hsymm : ∀ x y, ρ x y = ρ y x) (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    {s : ℝ} (hsep : ∀ j k : Option (Fin M), j ≠ k → ENNReal.ofReal (2 * s) ≤ ρ (θ j) (θ k))
    (hkl : ∀ j : Fin M, klDiv (P j) P₀ ≤ ENNReal.ofReal (Real.log M / 16))
    (θhat : Ω → Θ)
    (hmeas : ∀ k : Option (Fin M), MeasurableSet {ω | ENNReal.ofReal s ≤ ρ (θ k) (θhat ω)}) :
    (1 / 8 : ℝ) ≤
      ⨆ k : Option (Fin M),
        (Option.elim' P₀ P k).real {ω | ENNReal.ofReal s ≤ ρ (θ k) (θhat ω)} := by
  obtain ⟨k, hk⟩ := tsybakov_fano_exists hM P₀ P θ ρ hsymm htri hsep hkl θhat hmeas
  exact hk.trans (le_ciSup (Set.Finite.bddAbove (Set.finite_range
    (fun j : Option (Fin M) =>
      (Option.elim' P₀ P j).real {ω | ENNReal.ofReal s ≤ ρ (θ j) (θhat ω)}))) k)

end FanoLemma

/-! ### Section 2: Minimax Uniform Error Lower Bound (`theorem:UniformErrorLowerBound`) -/

section MinimaxUniformLower

/-- Extended uniform (`ℓ_∞`) distance on `[0, 1]^d`, taking values in `ℝ≥0∞` so that unbounded
estimators never suffer from real-`sSup` totalization to `0`. -/
noncomputable def cubeSupEDist (d : ℕ) (f g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ minimaxCube d, edist (f x) (g x)

theorem cubeSupEDist_def (d : ℕ) (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    cubeSupEDist d f g = ⨆ x ∈ minimaxCube d, edist (f x) (g x) := by rfl

theorem cubeSupEDist_comm (d : ℕ) (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    cubeSupEDist d f g = cubeSupEDist d g f := by
  simp only [cubeSupEDist_def, edist_comm]

theorem cubeSupEDist_triangle (d : ℕ) (f g h : EuclideanSpace ℝ (Fin d) → ℝ) :
    cubeSupEDist d f h ≤ cubeSupEDist d f g + cubeSupEDist d g h :=
  iSup₂_le fun x hx => (edist_triangle (f x) (g x) (h x)).trans
    (add_le_add (le_biSup (fun y => edist (f y) (g y)) hx)
      (le_biSup (fun y => edist (g y) (h y)) hx))

theorem le_cubeSupEDist {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ minimaxCube d) :
    ENNReal.ofReal |f x - g x| ≤ cubeSupEDist d f g := by
  rw [← Real.dist_eq, ← edist_dist]
  exact le_biSup (fun y => edist (f y) (g y)) hx

/-- For functions whose pointwise difference is bounded on `minimaxCube d`, `cubeSupEDist` agrees
with `ENNReal.ofReal` of the real supremum `⨆ x : minimaxCube d, |f x - g x|`. -/
theorem cubeSupEDist_eq_ofReal_ciSup {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hbdd : BddAbove (Set.range fun x : minimaxCube d => |f x.1 - g x.1|)) :
    cubeSupEDist d f g = ENNReal.ofReal (⨆ x : minimaxCube d, |f x.1 - g x.1|) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ minimaxCube d :=
    mem_minimaxCube.mpr fun _ => ⟨le_rfl, zero_le_one⟩
  have : Nonempty (minimaxCube d) := ⟨⟨0, h0⟩⟩
  have hne : cubeSupEDist d f g ≠ ∞ := by
    obtain ⟨B, hB⟩ := hbdd
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := B)) (iSup₂_le fun y hy => ?_)
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (hB ⟨⟨y, hy⟩, rfl⟩)
  apply le_antisymm
  · refine iSup₂_le fun x hx => ?_
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd ⟨x, hx⟩)
  · rw [ENNReal.ofReal_le_iff_le_toReal hne]
    exact ciSup_le fun ⟨x, hx⟩ => (ENNReal.ofReal_le_iff_le_toReal hne).mp (le_cubeSupEDist hx)

/-- The class `Σ^α(L)` of measurable `[0, 1]`-valued `(α, L)`-Hölder regression functions on
`minimaxCube d`. -/
def holderRegClass (d : ℕ) (α L : ℝ≥0) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  { ζ | Measurable ζ ∧ (∀ x, ζ x ∈ Set.Icc (0 : ℝ) 1) ∧ HolderOnWith L α ζ (minimaxCube d) }

theorem mem_holderRegClass {d : ℕ} {α L : ℝ≥0} {ζ : EuclideanSpace ℝ (Fin d) → ℝ} :
    ζ ∈ holderRegClass d α L ↔
      Measurable ζ ∧ (∀ x, ζ x ∈ Set.Icc (0 : ℝ) 1) ∧ HolderOnWith L α ζ (minimaxCube d) := by rfl

theorem holderRegClass_measurable {d : ℕ} {α L : ℝ≥0} {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ : ζ ∈ holderRegClass d α L) : Measurable ζ := (mem_holderRegClass.mp hζ).1

theorem holderRegClass_mem_Icc {d : ℕ} {α L : ℝ≥0} {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ : ζ ∈ holderRegClass d α L) (x : EuclideanSpace ℝ (Fin d)) :
    ζ x ∈ Set.Icc (0 : ℝ) 1 := (mem_holderRegClass.mp hζ).2.1 x

/-- Explicit positive constant depending only on `d, α, L` for `theorem:UniformErrorLowerBound`. -/
noncomputable def uniformLowerConst (d : ℕ) (α L : ℝ≥0) : ℝ :=
  (min (1 / 2 : ℝ) ((L : ℝ) / 8) / 4) *
    ((d : ℝ) / (64 * (2 * (α : ℝ) + (d : ℝ)))) ^ ((α : ℝ) / (2 * (α : ℝ) + (d : ℝ)))

theorem uniformLowerConst_pos {d : ℕ} (hd : 1 ≤ d) {α L : ℝ≥0} (hL : 0 < L) :
    0 < uniformLowerConst d α L := by
  unfold uniformLowerConst
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hL_pos : (0 : ℝ) < (L : ℝ) := hL
  have hmin_pos : 0 < min (1 / 2 : ℝ) ((L : ℝ) / 8) := lt_min (by norm_num) (by positivity)
  have hden_pos : 0 < 64 * (2 * (α : ℝ) + (d : ℝ)) := by positivity
  exact mul_pos (by positivity) (Real.rpow_pos_of_pos (div_pos hd_pos hden_pos) _)

/-- Helper bound: `(Real.log u)^2 ≤ 4 * u` for all `1 ≤ u`. -/
private lemma sq_log_le_four_mul {u : ℝ} (hu : 1 ≤ u) : (Real.log u) ^ 2 ≤ 4 * u := by
  have hu0 : 0 < u := by linarith
  have hs : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
  have hlog_eq : Real.log u = 2 * Real.log (Real.sqrt u) := by
    conv_lhs => rw [← Real.sq_sqrt hu0.le]
    rw [Real.log_pow]; norm_num
  have h1 : Real.log (Real.sqrt u) ≤ Real.sqrt u := by
    linarith [Real.log_le_sub_one_of_pos hs]
  have hlog_nn : 0 ≤ Real.log (Real.sqrt u) := Real.log_nonneg (Real.one_le_sqrt.mpr hu)
  rw [hlog_eq]; nlinarith [Real.sq_sqrt hu0.le]

/-- Explicit-constant minimax uniform error lower bound (`main.tex:535-541`,
`theorem:UniformErrorLowerBound`), existential form: for every estimator `ηhat` with measurable
uniform-error distances over `holderRegClass d α L`, there exists `ζ ∈ holderRegClass d α L`
incurring uniform error at least
`uniformLowerConst d α L * (log(n * r) / n)^(α / (2α + d)) * r^((α + d) / (2α + d))` with
probability at least `1 / 8`. -/
theorem uniform_error_lower_bound_exists {d n : ℕ} (hd : 1 ≤ d) {α L : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hnr : 1 < (n : ℝ) * r)
    (ηhat : (Fin n → EuclideanSpace ℝ (Fin d) × Bool) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (hmeas : ∀ ζ ∈ holderRegClass d α L,
      Measurable fun ω => cubeSupEDist d (fun x => r * ζ x) (ηhat ω)) :
    ∃ (ζ : EuclideanSpace ℝ (Fin d) → ℝ) (hζ : ζ ∈ holderRegClass d α L),
      (1 / 8 : ℝ) ≤
        (jointLawIID d n (fun x => r * ζ x) ((holderRegClass_measurable hζ).const_mul r) (fun x =>
          ⟨mul_nonneg hr.1.le (holderRegClass_mem_Icc hζ x).1,
            (mul_le_of_le_one_left (holderRegClass_mem_Icc hζ x).1 hr.2).trans
              (holderRegClass_mem_Icc hζ x).2⟩)).real
          { ω | ENNReal.ofReal
              (uniformLowerConst d α L *
                (Real.log ((n : ℝ) * r) / (n : ℝ)) ^ ((α : ℝ) / (2 * (α : ℝ) + (d : ℝ))) *
                r ^ (((α : ℝ) + (d : ℝ)) / (2 * (α : ℝ) + (d : ℝ)))) ≤
              cubeSupEDist d (fun x => r * ζ x) (ηhat ω) } := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hα_pos : (0 : ℝ) < (α : ℝ) := hα0
  have hα_le1 : (α : ℝ) ≤ 1 := hα1
  have hr0 : 0 < r := hr.1; have hr1 : r ≤ 1 := hr.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonpos_of_nonneg hle hr0.le]
  set u : ℝ := (n : ℝ) * r
  have hu1 : 1 < u := hnr
  have hlogu_pos : 0 < Real.log u := Real.log_pos hu1
  have hlogu_lt : Real.log u < u := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < u)]
  set β : ℝ := 2 * (α : ℝ) + (d : ℝ)
  have hβ_pos : 0 < β := by positivity
  have hd_lt_β : (d : ℝ) < β := by dsimp [β]; linarith
  set A : ℝ := 64 * β * u / ((d : ℝ) * Real.log u)
  have hA_gt64 : 64 < A := by
    dsimp [A]; rw [lt_div_iff₀ (mul_pos hd_pos hlogu_pos)]
    linarith [mul_lt_mul hd_lt_β hlogu_lt.le hlogu_pos hβ_pos.le]
  have hA_pos : 0 < A := by linarith
  set M_real : ℝ := A ^ (1 / β)
  have hMreal_gt1 : 1 < M_real := Real.one_lt_rpow (by linarith) (div_pos one_pos hβ_pos)
  set M : ℕ := ⌈M_real⌉₊
  have hMreal_le : M_real ≤ (M : ℝ) := Nat.le_ceil M_real
  have hM_ge2 : 2 ≤ M := by
    by_contra hlt
    have hle1 : (M : ℝ) ≤ 1 := by exact_mod_cast (by omega : M ≤ 1)
    linarith
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_lt : (M : ℝ) < 2 * M_real := by
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ M_real)]
  have hMd_ge2 : 2 ≤ M ^ d := hM_ge2.trans (Nat.le_self_pow (by omega : d ≠ 0) M)
  have hkl_budget : 2 * u * (M : ℝ) ^ (-β) ≤ Real.log ((M ^ d : ℕ) : ℝ) / 16 := by
    have hMreal_pow : M_real ^ β = A := by
      dsimp [M_real]; rw [← Real.rpow_mul hA_pos.le, one_div_mul_cancel hβ_pos.ne', Real.rpow_one]
    have hneg_le : (M : ℝ) ^ (-β) ≤ A⁻¹ := by
      rw [Real.rpow_neg hM_pos.le]
      exact inv_anti₀ hA_pos (hMreal_pow ▸ Real.rpow_le_rpow (by linarith) hMreal_le hβ_pos.le)
    have hstep1 : 2 * u * (M : ℝ) ^ (-β) ≤ ((d : ℝ) / (32 * β)) * Real.log u := by
      calc 2 * u * (M : ℝ) ^ (-β)
          ≤ 2 * u * A⁻¹ := mul_le_mul_of_nonneg_left hneg_le (by positivity)
        _ = ((d : ℝ) / (32 * β)) * Real.log u := by
            dsimp [A]; field_simp [hd_pos.ne', hβ_pos.ne', hlogu_pos.ne']; ring
    have hA_ge : 64 * u / Real.log u ≤ A := by
      dsimp [A]; rw [div_le_div_iff₀ hlogu_pos (mul_pos hd_pos hlogu_pos)]
      have hul : 0 < u * Real.log u := mul_pos (by linarith) hlogu_pos
      nlinarith [hd_lt_β]
    have hu_le_Asq : u ≤ A ^ 2 := by
      have hsq_log := sq_log_le_four_mul hu1.le
      have h64_nn : 0 ≤ 64 * u / Real.log u := by positivity
      have hkey : u ≤ (64 * u / Real.log u) ^ 2 := by
        rw [div_pow, le_div_iff₀ (sq_pos_of_pos hlogu_pos)]; nlinarith [hu1]
      exact hkey.trans (by nlinarith)
    have hlogu_le : Real.log u ≤ 2 * Real.log A := by
      have h := Real.log_le_log (by linarith) hu_le_Asq
      rw [Real.log_pow] at h; simpa using h
    have hlogMreal : Real.log M_real = Real.log A / β := by
      dsimp [M_real]; rw [Real.log_rpow hA_pos, one_div, mul_comm, div_eq_mul_inv]
    rw [show Real.log ((M ^ d : ℕ) : ℝ) / 16 = ((d : ℝ) / 16) * Real.log (M : ℝ) by
      push_cast; rw [Real.log_pow]; ring]
    calc 2 * u * (M : ℝ) ^ (-β)
        ≤ ((d : ℝ) / (32 * β)) * Real.log u := hstep1
      _ ≤ ((d : ℝ) / (32 * β)) * (2 * Real.log A) :=
          mul_le_mul_of_nonneg_left hlogu_le (by positivity)
      _ = ((d : ℝ) / 16) * Real.log M_real := by rw [hlogMreal]; field_simp [hβ_pos.ne']; ring
      _ ≤ ((d : ℝ) / 16) * Real.log (M : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hMreal_le) (by positivity)
  let c₀ : ℝ := min (1 / 2 : ℝ) ((L : ℝ) / 8)
  have hc₀_nn : 0 ≤ c₀ := le_min (by norm_num) (by positivity)
  have hc₀_half : c₀ ≤ 1 / 2 := min_le_left _ _
  have hc₀_L : c₀ ≤ (L : ℝ) / 8 := min_le_right _ _
  let δ : ℝ := c₀ * (M : ℝ) ^ (-(α : ℝ))
  have hδ0 : 0 ≤ δ := mul_nonneg hc₀_nn (Real.rpow_nonneg hM_pos.le _)
  have hδ_le : δ ≤ (1 / 2 : ℝ) * (M : ℝ) ^ (-(α : ℝ)) :=
    mul_le_mul_of_nonneg_right hc₀_half (Real.rpow_nonneg hM_pos.le _)
  have hδ_half : δ ≤ 1 / 2 := by
    have hpow : (M : ℝ) ^ (-(α : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hM_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast hM1) α.coe_nonneg)
    linarith
  let ζ₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun _ => 1 / 4
  let ζ_bump (m : Fin d → Fin M) : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x => 1 / 4 + δ * bumpGrid d M m x
  have hζ₀_mem : ζ₀ ∈ holderRegClass d α L :=
    ⟨measurable_const, fun _ => ⟨by norm_num, by norm_num⟩, fun x _ y _ => by simp [ζ₀]⟩
  have hζ_bump_mem (m : Fin d → Fin M) : ζ_bump m ∈ holderRegClass d α L := by
    refine ⟨measurable_const.add (measurable_const.mul (continuous_bumpGrid d M m).measurable),
      fun x => ?_, fun x _ y _ => ?_⟩
    · have hb := bumpGrid_mem_Icc d M m x
      dsimp [ζ_bump]; exact ⟨by nlinarith [hb.1], by nlinarith [hb.1, hb.2]⟩
    · have hgh := bumpGrid_holderWith d M m hα1 x y
      have hed : edist (ζ_bump m x) (ζ_bump m y) =
          ENNReal.ofReal δ * edist (bumpGrid d M m x) (bumpGrid d M m y) := by
        rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← ENNReal.ofReal_mul hδ0]
        congr 1
        rw [show ζ_bump m x - ζ_bump m y = δ * (bumpGrid d M m x - bumpGrid d M m y) by
          dsimp [ζ_bump]; ring, abs_mul, abs_of_nonneg hδ0]
      rw [hed]
      calc ENNReal.ofReal δ * edist (bumpGrid d M m x) (bumpGrid d M m y)
          ≤ (ENNReal.ofReal δ * ((4 * (2 * (M : ℝ≥0)) ^ (α : ℝ) : ℝ≥0) : ℝ≥0∞)) *
              edist x y ^ (α : ℝ) := by rw [mul_assoc]; gcongr
        _ ≤ (L : ℝ≥0∞) * edist x y ^ (α : ℝ) := by
            gcongr
            rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hδ0]
            refine ENNReal.ofReal_le_ofReal ?_
            push_cast
            rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hM_pos.le]
            have hcancel : (M : ℝ) ^ (-(α : ℝ)) * (M : ℝ) ^ (α : ℝ) = 1 := by
              rw [← Real.rpow_add hM_pos, neg_add_cancel, Real.rpow_zero]
            have h2a : (2 : ℝ) ^ (α : ℝ) ≤ 2 :=
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) hα_le1).trans_eq (Real.rpow_one 2)
            have hprod : δ * (4 * ((2 : ℝ) ^ (α : ℝ) * (M : ℝ) ^ (α : ℝ))) =
                c₀ * (4 * (2 : ℝ) ^ (α : ℝ)) := by
              dsimp [δ]
              calc c₀ * (M : ℝ) ^ (-(α : ℝ)) * (4 * ((2 : ℝ) ^ (α : ℝ) * (M : ℝ) ^ (α : ℝ)))
                  = c₀ * (4 * (2 : ℝ) ^ (α : ℝ)) *
                      ((M : ℝ) ^ (-(α : ℝ)) * (M : ℝ) ^ (α : ℝ)) := by ring
                _ = c₀ * (4 * (2 : ℝ) ^ (α : ℝ)) := by rw [hcancel, mul_one]
            rw [hprod]; nlinarith [hc₀_nn, hc₀_L, h2a]
  let e : Fin (M ^ d) ≃ (Fin d → Fin M) := (Fintype.equivFinOfCardEq (by simp)).symm
  have hηI_of (ζ : EuclideanSpace ℝ (Fin d) → ℝ) (hζ : ζ ∈ holderRegClass d α L) (x : _) :
      r * ζ x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hr0.le (holderRegClass_mem_Icc hζ x).1,
      (mul_le_of_le_one_left (holderRegClass_mem_Icc hζ x).1 hr1).trans
        (holderRegClass_mem_Icc hζ x).2⟩
  let P₀ : Measure (Fin n → EuclideanSpace ℝ (Fin d) × Bool) :=
    jointLawIID d n (fun x => r * ζ₀ x) ((holderRegClass_measurable hζ₀_mem).const_mul r)
      (hηI_of ζ₀ hζ₀_mem)
  let P (j : Fin (M ^ d)) : Measure (Fin n → EuclideanSpace ℝ (Fin d) × Bool) :=
    jointLawIID d n (fun x => r * ζ_bump (e j) x)
      ((holderRegClass_measurable (hζ_bump_mem (e j))).const_mul r)
      (hηI_of (ζ_bump (e j)) (hζ_bump_mem (e j)))
  let θ : Option (Fin (M ^ d)) → (EuclideanSpace ℝ (Fin d) → ℝ) :=
    Option.elim' (fun x => r * ζ₀ x) (fun j x => r * ζ_bump (e j) x)
  set s : ℝ := uniformLowerConst d α L *
    (Real.log u / (n : ℝ)) ^ ((α : ℝ) / β) * r ^ (((α : ℝ) + (d : ℝ)) / β)
  have h2s_le : 2 * s ≤ r * δ := by
    have hM_rpow : (2 * M_real) ^ (-(α : ℝ)) ≤ (M : ℝ) ^ (-(α : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hM_pos hM_lt.le (by linarith)
    have h2_neg : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(α : ℝ)) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hα_le1).trans_eq (Real.rpow_one 2))
    have hMreal_neg : M_real ^ (-(α : ℝ)) =
        ((d : ℝ) / (64 * β)) ^ ((α : ℝ) / β) * (Real.log u / (n : ℝ)) ^ ((α : ℝ) / β) *
          r ^ (-((α : ℝ) / β)) := by
      have h1 : M_real ^ (-(α : ℝ)) = A ^ (-((α : ℝ) / β)) := by
        dsimp [M_real]; rw [← Real.rpow_mul hA_pos.le]; congr 1; ring
      rw [h1, Real.rpow_neg hA_pos.le, ← Real.inv_rpow hA_pos.le]
      have hAinv : A⁻¹ = ((d : ℝ) / (64 * β)) * ((Real.log u / (n : ℝ)) * r⁻¹) := by
        dsimp [A, u]; field_simp [hd_pos.ne', hβ_pos.ne', hn_pos.ne', hr0.ne', hlogu_pos.ne']
      rw [hAinv, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (inv_nonneg.mpr hr0.le),
        Real.inv_rpow hr0.le, ← Real.rpow_neg hr0.le, mul_assoc]
    have hr_pow : r * r ^ (-((α : ℝ) / β)) = r ^ (((α : ℝ) + (d : ℝ)) / β) := by
      calc r * r ^ (-((α : ℝ) / β))
          = r ^ (1 : ℝ) * r ^ (-((α : ℝ) / β)) := by rw [Real.rpow_one]
        _ = r ^ (1 + -((α : ℝ) / β)) := (Real.rpow_add hr0 _ _).symm
        _ = r ^ (((α : ℝ) + (d : ℝ)) / β) := by congr 1; dsimp [β]; field_simp [hβ_pos.ne']; ring
    have h2s_eq : 2 * s = r * ((c₀ / 2) * M_real ^ (-(α : ℝ))) := by
      dsimp [s, uniformLowerConst, c₀]; rw [hMreal_neg]
      have : r * (c₀ / 2 * (((d : ℝ) / (64 * β)) ^ ((α : ℝ) / β) *
          (Real.log u / (n : ℝ)) ^ ((α : ℝ) / β) * r ^ (-((α : ℝ) / β)))) =
          c₀ / 2 * ((d : ℝ) / (64 * β)) ^ ((α : ℝ) / β) *
          (Real.log u / (n : ℝ)) ^ ((α : ℝ) / β) * (r * r ^ (-((α : ℝ) / β))) := by ring
      rw [this, hr_pow]; ring
    rw [h2s_eq]
    refine mul_le_mul_of_nonneg_left ?_ hr0.le
    dsimp [δ]
    calc c₀ / 2 * M_real ^ (-(α : ℝ))
        = c₀ * ((1 / 2 : ℝ) * M_real ^ (-(α : ℝ))) := by ring
      _ ≤ c₀ * ((2 : ℝ) ^ (-(α : ℝ)) * M_real ^ (-(α : ℝ))) := by gcongr
      _ = c₀ * (2 * M_real) ^ (-(α : ℝ)) := by rw [Real.mul_rpow (by norm_num) (by linarith)]
      _ ≤ c₀ * (M : ℝ) ^ (-(α : ℝ)) := mul_le_mul_of_nonneg_left hM_rpow hc₀_nn
  have hsep_none (k : Fin (M ^ d)) :
      ENNReal.ofReal (2 * s) ≤ cubeSupEDist d (θ none) (θ (some k)) := by
    refine (ENNReal.ofReal_le_ofReal h2s_le).trans ?_
    have hval : |θ none (bumpCenter d M (e k)) - θ (some k) (bumpCenter d M (e k))| = r * δ := by
      simp only [θ, Option.elim', ζ₀, ζ_bump, bumpGrid_center, mul_one]
      rw [show r * (1 / 4) - r * (1 / 4 + δ) = -(r * δ) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg hr0.le hδ0)]
    rw [← hval]
    exact le_cubeSupEDist (bumpCenter_mem_minimaxCube (e k))
  have hsep : ∀ j k : Option (Fin (M ^ d)), j ≠ k →
      ENNReal.ofReal (2 * s) ≤ cubeSupEDist d (θ j) (θ k) := by
    intro j k hne
    cases j with
    | none =>
      cases k with
      | none => exact absurd rfl hne
      | some k => exact hsep_none k
    | some j =>
      cases k with
      | none => rw [cubeSupEDist_comm]; exact hsep_none j
      | some k =>
        have hjk : e j ≠ e k := fun h => hne (congrArg some (e.injective h))
        have hdisj := bumpGrid_disjoint hjk (bumpCenter d M (e j))
        have hzero : bumpGrid d M (e k) (bumpCenter d M (e j)) = 0 := by
          rw [bumpGrid_center] at hdisj; exact hdisj.resolve_left one_ne_zero
        refine (ENNReal.ofReal_le_ofReal h2s_le).trans ?_
        have hval : |θ (some j) (bumpCenter d M (e j)) - θ (some k) (bumpCenter d M (e j))| =
            r * δ := by
          simp only [θ, Option.elim', ζ_bump, bumpGrid_center, hzero, mul_one, mul_zero, add_zero]
          rw [show r * (1 / 4 + δ) - r * (1 / 4) = r * δ by ring,
            abs_of_nonneg (mul_nonneg hr0.le hδ0)]
        rw [← hval]
        exact le_cubeSupEDist (bumpCenter_mem_minimaxCube (e j))
  have hkl : ∀ j : Fin (M ^ d), klDiv (P j) P₀ ≤ ENNReal.ofReal (Real.log (M ^ d : ℕ) / 16) :=
    fun j => (klDiv_jointLawIID_bump_le hM1 hr hδ0 hδ_le (e j) _ _ _ _).trans
      (ENNReal.ofReal_le_ofReal (by simpa [u, β, mul_assoc] using hkl_budget))
  have hmeas_opt : ∀ k : Option (Fin (M ^ d)),
      MeasurableSet { ω | ENNReal.ofReal s ≤ cubeSupEDist d (θ k) (ηhat ω) } := fun k => by
    cases k with
    | none => exact measurableSet_le measurable_const (hmeas ζ₀ hζ₀_mem)
    | some j => exact measurableSet_le measurable_const (hmeas (ζ_bump (e j)) (hζ_bump_mem (e j)))
  obtain ⟨k, hk⟩ := tsybakov_fano_exists hMd_ge2 P₀ P θ (cubeSupEDist d)
    (cubeSupEDist_comm d) (cubeSupEDist_triangle d) hsep hkl ηhat hmeas_opt
  cases k with
  | none => exact ⟨ζ₀, hζ₀_mem, hk⟩
  | some j => exact ⟨ζ_bump (e j), hζ_bump_mem (e j), hk⟩

/-- Main Minimax Uniform Error Lower Bound (`main.tex:535-541`, `theorem:UniformErrorLowerBound`):
there exists `c > 0` depending only on `α, L, d` such that for all `n` and `r ∈ (0, 1]` with
`1 < n * r` and every estimator `ηhat` with measurable uniform-error distances over
`holderRegClass d α L`, the supremum over `ζ ∈ Σ^α(L)` of the error probability at rate
`c * (log(n * r) / n)^(α / (2α + d)) * r^((α + d) / (2α + d))` is at least `1 / 8`. -/
theorem uniform_error_lower_bound {d : ℕ} (hd : 1 ≤ d) {α L : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hL : 0 < L) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (r : ℝ) (hr : r ∈ Set.Ioc (0 : ℝ) 1), 1 < (n : ℝ) * r →
        ∀ (ηhat : (Fin n → EuclideanSpace ℝ (Fin d) × Bool) →
            (EuclideanSpace ℝ (Fin d) → ℝ)),
          (∀ ζ ∈ holderRegClass d α L,
            Measurable fun ω => cubeSupEDist d (fun x => r * ζ x) (ηhat ω)) →
          (1 / 8 : ℝ) ≤ ⨆ ζ : holderRegClass d α L,
            (jointLawIID d n (fun x => r * ζ.1 x) ((holderRegClass_measurable ζ.2).const_mul r)
              (fun x => ⟨mul_nonneg hr.1.le (holderRegClass_mem_Icc ζ.2 x).1,
                (mul_le_of_le_one_left (holderRegClass_mem_Icc ζ.2 x).1 hr.2).trans
                  (holderRegClass_mem_Icc ζ.2 x).2⟩)).real
              { ω | ENNReal.ofReal
                  (c * (Real.log ((n : ℝ) * r) / (n : ℝ)) ^ ((α : ℝ) / (2 * (α : ℝ) + (d : ℝ))) *
                    r ^ (((α : ℝ) + (d : ℝ)) / (2 * (α : ℝ) + (d : ℝ)))) ≤
                  cubeSupEDist d (fun x => r * ζ.1 x) (ηhat ω) } := by
  refine ⟨uniformLowerConst d α L, uniformLowerConst_pos hd hL, ?_⟩
  intro n r hr hnr ηhat hmeas
  obtain ⟨ζ, hζ, hbound⟩ := uniform_error_lower_bound_exists hd hα0 hα1 hr hnr ηhat hmeas
  have hbdd : BddAbove (Set.range fun ξ : holderRegClass d α L =>
      (jointLawIID d n (fun x => r * ξ.1 x) ((holderRegClass_measurable ξ.2).const_mul r)
        (fun x => ⟨mul_nonneg hr.1.le (holderRegClass_mem_Icc ξ.2 x).1,
          (mul_le_of_le_one_left (holderRegClass_mem_Icc ξ.2 x).1 hr.2).trans
            (holderRegClass_mem_Icc ξ.2 x).2⟩)).real
        { ω | ENNReal.ofReal
            (uniformLowerConst d α L *
              (Real.log ((n : ℝ) * r) / (n : ℝ)) ^ ((α : ℝ) / (2 * (α : ℝ) + (d : ℝ))) *
              r ^ (((α : ℝ) + (d : ℝ)) / (2 * (α : ℝ) + (d : ℝ)))) ≤
            cubeSupEDist d (fun x => r * ξ.1 x) (ηhat ω) }) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨ξ, rfl⟩
    have := instIsProbabilityMeasureJointLawIID d n (fun x => r * ξ.1 x)
      ((holderRegClass_measurable ξ.2).const_mul r)
      (fun x => ⟨mul_nonneg hr.1.le (holderRegClass_mem_Icc ξ.2 x).1,
        (mul_le_of_le_one_left (holderRegClass_mem_Icc ξ.2 x).1 hr.2).trans
          (holderRegClass_mem_Icc ξ.2 x).2⟩)
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  exact hbound.trans (le_ciSup hbdd ⟨ζ, hζ⟩)

/-- Real-valued supremum corollary of `uniform_error_lower_bound_exists` for bounded estimators
(e.g., `[0, 1]`-valued regression estimators), rewriting `cubeSupEDist` as
`⨆ x : minimaxCube d, |r * ζ x - ηhat ω x|`. -/
theorem uniform_error_lower_bound_real {d n : ℕ} (hd : 1 ≤ d) {α L : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hnr : 1 < (n : ℝ) * r)
    (ηhat : (Fin n → EuclideanSpace ℝ (Fin d) × Bool) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (hbdd : ∀ ω, BddAbove (Set.range fun x : minimaxCube d => |ηhat ω x.1|))
    (hmeas : ∀ ζ ∈ holderRegClass d α L,
      Measurable fun ω => ⨆ x : minimaxCube d, |r * ζ x.1 - ηhat ω x.1|) :
    ∃ (ζ : EuclideanSpace ℝ (Fin d) → ℝ) (hζ : ζ ∈ holderRegClass d α L),
      (1 / 8 : ℝ) ≤
        (jointLawIID d n (fun x => r * ζ x) ((holderRegClass_measurable hζ).const_mul r) (fun x =>
          ⟨mul_nonneg hr.1.le (holderRegClass_mem_Icc hζ x).1,
            (mul_le_of_le_one_left (holderRegClass_mem_Icc hζ x).1 hr.2).trans
              (holderRegClass_mem_Icc hζ x).2⟩)).real
          { ω | uniformLowerConst d α L *
              (Real.log ((n : ℝ) * r) / (n : ℝ)) ^ ((α : ℝ) / (2 * (α : ℝ) + (d : ℝ))) *
              r ^ (((α : ℝ) + (d : ℝ)) / (2 * (α : ℝ) + (d : ℝ))) ≤
              ⨆ x : minimaxCube d, |r * ζ x.1 - ηhat ω x.1| } := by
  have hbdd_diff : ∀ ζ ∈ holderRegClass d α L, ∀ ω,
      BddAbove (Set.range fun x : minimaxCube d => |r * ζ x.1 - ηhat ω x.1|) := by
    intro ζ hζ ω
    obtain ⟨B, hB⟩ := hbdd ω
    refine ⟨1 + B, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hmem : r * ζ x.1 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hr.1.le (holderRegClass_mem_Icc hζ x.1).1,
        (mul_le_of_le_one_left (holderRegClass_mem_Icc hζ x.1).1 hr.2).trans
          (holderRegClass_mem_Icc hζ x.1).2⟩
    have h1 : |r * ζ x.1| ≤ 1 := by rw [abs_of_nonneg hmem.1]; exact hmem.2
    linarith [abs_sub (r * ζ x.1) (ηhat ω x.1), hB ⟨x, rfl⟩]
  have hmeas_e : ∀ ζ ∈ holderRegClass d α L,
      Measurable fun ω => cubeSupEDist d (fun x => r * ζ x) (ηhat ω) := fun ζ hζ => by
    rw [show (fun ω => cubeSupEDist d (fun x => r * ζ x) (ηhat ω)) =
        fun ω => ENNReal.ofReal (⨆ x : minimaxCube d, |r * ζ x.1 - ηhat ω x.1|) from
      funext fun ω => cubeSupEDist_eq_ofReal_ciSup (hbdd_diff ζ hζ ω)]
    exact (hmeas ζ hζ).ennreal_ofReal
  obtain ⟨ζ, hζ, hbound⟩ := uniform_error_lower_bound_exists hd hα0 hα1 hr hnr ηhat hmeas_e
  refine ⟨ζ, hζ, ?_⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ minimaxCube d :=
    mem_minimaxCube.mpr fun _ => ⟨le_rfl, zero_le_one⟩
  have hset : { ω | ENNReal.ofReal
      (uniformLowerConst d α L *
        (Real.log ((n : ℝ) * r) / (n : ℝ)) ^ ((α : ℝ) / (2 * (α : ℝ) + (d : ℝ))) *
        r ^ (((α : ℝ) + (d : ℝ)) / (2 * (α : ℝ) + (d : ℝ)))) ≤
      cubeSupEDist d (fun x => r * ζ x) (ηhat ω) } =
    { ω | uniformLowerConst d α L *
        (Real.log ((n : ℝ) * r) / (n : ℝ)) ^ ((α : ℝ) / (2 * (α : ℝ) + (d : ℝ))) *
        r ^ (((α : ℝ) + (d : ℝ)) / (2 * (α : ℝ) + (d : ℝ))) ≤
      ⨆ x : minimaxCube d, |r * ζ x.1 - ηhat ω x.1| } := by
    ext ω; simp only [Set.mem_ofPred_eq]
    rw [cubeSupEDist_eq_ofReal_ciSup (hbdd_diff ζ hζ ω)]
    have : Nonempty (minimaxCube d) := ⟨⟨0, h0⟩⟩
    exact ENNReal.ofReal_le_ofReal_iff
      ((abs_nonneg _).trans (le_ciSup (hbdd_diff ζ hζ ω) ⟨0, h0⟩))
  rwa [hset] at hbound

/-- Joint intended-domain non-vacuity witness for `uniform_error_lower_bound_real`: for
`d = 1, α = 1, L = 1, n = 4, r = 1/2` and the constant estimator `ηhat ≡ 1/2`, all hypotheses hold
with strictly positive rate threshold and worst-case error probability at least `1 / 8`. -/
theorem uniform_error_lower_bound_nonvacuous :
    0 < uniformLowerConst 1 1 1 *
      (Real.log ((4 : ℝ) * (1 / 2)) / (4 : ℝ)) ^ ((1 : ℝ) / (2 * (1 : ℝ) + (1 : ℝ))) *
      (1 / 2 : ℝ) ^ (((1 : ℝ) + (1 : ℝ)) / (2 * (1 : ℝ) + (1 : ℝ))) ∧
    ∃ (ζ : EuclideanSpace ℝ (Fin 1) → ℝ) (hζ : ζ ∈ holderRegClass 1 1 1),
      (1 / 8 : ℝ) ≤
        (jointLawIID 1 4 (fun x => (1 / 2 : ℝ) * ζ x)
          ((holderRegClass_measurable hζ).const_mul _) (fun x =>
            ⟨by linarith [(holderRegClass_mem_Icc hζ x).1],
              by linarith [(holderRegClass_mem_Icc hζ x).1,
                (holderRegClass_mem_Icc hζ x).2]⟩)).real
          { _ω | uniformLowerConst 1 1 1 *
              (Real.log ((4 : ℝ) * (1 / 2)) / (4 : ℝ)) ^ ((1 : ℝ) / (2 * (1 : ℝ) + (1 : ℝ))) *
              (1 / 2 : ℝ) ^ (((1 : ℝ) + (1 : ℝ)) / (2 * (1 : ℝ) + (1 : ℝ))) ≤
              ⨆ x : minimaxCube 1, |(1 / 2 : ℝ) * ζ x.1 - (1 / 2 : ℝ)| } := by
  have hc : 0 < uniformLowerConst 1 1 1 := uniformLowerConst_pos le_rfl one_pos
  have hlog : 0 < Real.log ((4 : ℝ) * (1 / 2)) := Real.log_pos (by norm_num)
  refine ⟨mul_pos (mul_pos hc (Real.rpow_pos_of_pos (by positivity) _))
    (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  simpa using uniform_error_lower_bound_real (d := 1) (n := 4) le_rfl
    (α := 1) (L := 1) one_pos le_rfl (r := 1 / 2) ⟨by norm_num, by norm_num⟩ (by norm_num)
    (fun _ _ => (1 / 2 : ℝ))
    (fun _ => ⟨1 / 2, by rintro _ ⟨_, rfl⟩; norm_num⟩)
    (fun _ _ => measurable_const)

end MinimaxUniformLower

end Papers.arxiv_2107_01777
