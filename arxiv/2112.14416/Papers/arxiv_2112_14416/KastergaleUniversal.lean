module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Barmpalias, Lu Liu, "Irreducibility
   of enumerable betting strategies", arXiv:2112.14416, https://arxiv.org/abs/2112.14416.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14416.KastergaleStageRat
public import Papers.arxiv_2112_14416.SidedApproxClasses

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding

/-!
# Kastergale Approximation-Class Membership and Universal Enumeration

Building on `Papers.arxiv_2112_14416.KastergaleStageRat` and
`Papers.arxiv_2112_14416.SidedApproxClasses`, this module establishes:

1. **Finite stage-list membership (`list_ofFn_kasterStageRat_mem_kastergaleApproxClass`)**:
   every finite prefix of constructive rational approximations `kasterStageRat e_d e_p` belongs
   to `kastergaleApproxClass`.
2. **Universal enumeration of kastergales (`exists_enumCEKastergale_eq_of_nil_le_one`)**:
   every kastergale `d` with `d [] ≤ 1` equals `enumCEKastergale e_d e_p` for suitable indices
   `e_d, e_p : ℕ`.

## Main declarations

- `Papers.arxiv_2112_14416.list_ofFn_kasterStageRat_mem_kastergaleApproxClass`
- `Papers.arxiv_2112_14416.exists_enumCEKastergale_eq_of_nil_le_one`

## Source correspondence

Corresponds to `arXiv:2112.14416`:
- `partialsided5.tex` (Section 3, lines 21–48, completeness of the universal kastergale
  enumeration `enumCEKastergale`).
- `generalizebetting3combine.tex` (Example 4.1, lines 31–37, membership of finite kastergale
  stage approximations in `kastergaleApproxClass`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_14416

open Computability
open scoped Topology

/-- Every finite prefix of `kasterStageRat e_d e_p` approximations lies in
`kastergaleApproxClass`. -/
theorem list_ofFn_kasterStageRat_mem_kastergaleApproxClass (e_d e_p s : ℕ) :
    (List.ofFn fun r : Fin (s + 1) ↦ fun σ ↦ (kasterStageRat e_d e_p r.1 σ : ℝ)) ∈
      kastergaleApproxClass := by
  refine mem_kastergaleApproxClass_of_optExtends (by simp) (fun M hM ↦ ?_)
    (isNondecreasingList_ofFn_rat (fun σ ↦ monotone_kasterStageRat e_d e_p σ) s)
    (partBoolApprox e_p) (optExtends_partBoolApprox_succ e_p) fun r hr ↦ ?_
  · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hM
    exact isSupermartingale_kasterStageRat e_d e_p r.1
  · simp only [List.length_ofFn] at hr
    simp only [List.getElem_ofFn]
    exact isOptSided_partBoolApprox_kasterStageRat e_d e_p r

private noncomputable def realOptEnvAux (p : List Bool → Option Bool) (t : List Bool → ℝ) :
    ℕ → List Bool → ℝ
  | 0, σ => max (t σ) 0
  | r + 1, σ =>
    match p σ with
    | some b =>
      let c0 := realOptEnvAux p t r (σ ++ [!b])
      let c1 := realOptEnvAux p t r (σ ++ [b])
      max (t σ) ((c0 + max c1 c0) / 2)
    | none =>
      max (t σ)
        (max (realOptEnvAux p t r (σ ++ [false])) (realOptEnvAux p t r (σ ++ [true])))

private lemma kasterStep_aux_le_realOptEnvAux {e_d e_p : ℕ} {p_true : List Bool → Option Bool}
    {K : List Bool → ℝ} {τ₀ : List Bool} {q₀ : ℚ}
    (hK_sm : IsSupermartingale K) (hK_le : ∀ s σ, (kasterStageRat e_d e_p s σ : ℝ) ≤ K σ) :
    ∀ (s k : ℕ), τ₀.length ≤ s →
      (∀ ρ ∈ wordsUpTo τ₀.length, partBoolApprox e_p (s + 1) ρ = p_true ρ) →
      ∀ (σ : List Bool), σ.length + k = τ₀.length →
        (optEnvelopeAux (partBoolApprox e_p (s + 1))
          (fun ρ ↦ max (kasterStageRat e_d e_p s ρ) (if ρ = τ₀ then q₀ else 0))
          (s + 1 - σ.length) σ : ℝ) ≤
          realOptEnvAux p_true (fun ρ ↦ max (K ρ) (if ρ = τ₀ then (q₀ : ℝ) else 0)) k σ
  | s, 0, hτs, _, σ, hlen => by
    have hσeq : σ.length = τ₀.length := by omega
    let M := kasterStageRat e_d e_p s
    let t := fun ρ ↦ max (M ρ) (if ρ = τ₀ then q₀ else 0)
    have hM_sm : IsSupermartingale (fun ρ ↦ (M ρ : ℝ)) :=
      isSupermartingale_kasterStageRat e_d e_p s
    have hM_sided : IsOptSided (partBoolApprox e_p (s + 1)) (fun ρ ↦ (M ρ : ℝ)) :=
      (isOptSided_partBoolApprox_kasterStageRat e_d e_p s).of_optExtends
        (optExtends_partBoolApprox_succ e_p s)
    by_cases hστ : σ = τ₀
    · subst hστ
      have hdepth : s + 1 - σ.length = (s - σ.length) + 1 := by omega
      have hc (b : Bool) : optEnvelopeAux (partBoolApprox e_p (s + 1)) t (s - σ.length)
          (σ ++ [b]) = M (σ ++ [b]) := by
        rw [optEnvelopeAux_congr_subtree _ (s - σ.length) (σ ++ [b]) fun ρ hpre _ ↦ by
            have hlt : σ.length < ρ.length := lt_of_lt_of_le (by simp) hpre.length_le
            have hne : ρ ≠ σ := fun heq ↦ by rw [heq] at hlt; omega
            simp only [t, hne, ↓reduceIte]
            exact max_eq_left ((Rat.cast_nonneg (K := ℝ)).mp (hM_sm.nonneg ρ)),
          optEnvelopeAux_eq_of_isOptSided hM_sm hM_sided]
      have hstep : (M (σ ++ [false]) : ℝ) + (M (σ ++ [true]) : ℝ) ≤ 2 * (M σ : ℝ) :=
        hM_sm.step_le σ
      have hs := isOptSided_iff.mp hM_sided σ
      have heq_t : optEnvelopeAux (partBoolApprox e_p (s + 1)) t (s + 1 - σ.length) σ = t σ := by
        rw [hdepth, optEnvelopeAux_succ]
        cases hp : partBoolApprox e_p (s + 1) σ with
        | some b =>
          dsimp only; rw [hp] at hs; rw [hc (!b), hc b]
          have hle_b : M (σ ++ [!b]) ≤ M (σ ++ [b]) := Rat.cast_le.mp hs
          rw [max_eq_left hle_b]
          have havg : ((M (σ ++ [!b]) + M (σ ++ [b])) / 2 : ℚ) ≤ M σ := by
            refine (Rat.cast_le (K := ℝ)).mp ?_; push_cast
            cases b <;> simp only [Bool.not_false, Bool.not_true] at hstep ⊢ <;> linarith
          exact max_eq_left (havg.trans (le_max_left _ _))
        | none =>
          dsimp only; rw [hp] at hs; rw [hc false, hc true]
          have heq_ft : M (σ ++ [false]) = M (σ ++ [true]) := Rat.cast_inj.mp hs
          have hle_ft : M (σ ++ [false]) ≤ M σ := by
            refine (Rat.cast_le (K := ℝ)).mp ?_; linarith
          rw [heq_ft, max_self]
          exact max_eq_left ((heq_ft ▸ hle_ft).trans (le_max_left _ _))
      rw [heq_t, realOptEnvAux]
      refine le_trans ?_ (le_max_left _ _)
      dsimp only [t]; simp only [↓reduceIte]; push_cast
      exact max_le (le_max_of_le_left (hK_le s σ)) (le_max_right _ _)
    · have heq_M :
          optEnvelopeAux (partBoolApprox e_p (s + 1)) t (s + 1 - σ.length) σ = M σ := by
        rw [optEnvelopeAux_congr_subtree _ (s + 1 - σ.length) σ fun ρ hpre _ ↦ by
            have hne : ρ ≠ τ₀ := by
              intro heq; rw [heq] at hpre
              exact hστ (List.IsPrefix.eq_of_length hpre hσeq)
            simp only [t, hne, ↓reduceIte]
            exact max_eq_left ((Rat.cast_nonneg (K := ℝ)).mp (hM_sm.nonneg ρ)),
          optEnvelopeAux_eq_of_isOptSided hM_sm hM_sided]
      rw [heq_M, realOptEnvAux]
      have hKσ := hK_le s σ
      simp only [hστ, ↓reduceIte]
      exact le_trans hKσ (le_max_of_le_left (le_max_left _ _))
  | s, k + 1, hτs, hp_eq, σ, hlen => by
    have hσlt : σ.length < τ₀.length := by omega
    have hpσ : partBoolApprox e_p (s + 1) σ = p_true σ :=
      hp_eq σ (mem_wordsUpTo_iff.mpr hσlt.le)
    have hdepth : s + 1 - σ.length = (s + 1 - (σ.length + 1)) + 1 := by omega
    have ih (b : Bool) := kasterStep_aux_le_realOptEnvAux (q₀ := q₀) hK_sm hK_le s k hτs hp_eq
      (σ ++ [b]) (by rw [List.length_append, List.length_singleton]; omega)
    have htσ : ((max (kasterStageRat e_d e_p s σ) (if σ = τ₀ then q₀ else 0) : ℚ) : ℝ) ≤
        max (K σ) (if σ = τ₀ then (q₀ : ℝ) else 0) := by
      have hne : σ ≠ τ₀ := fun h ↦ by rw [h] at hσlt; exact Nat.lt_irrefl _ hσlt
      simp only [hne, ↓reduceIte, Rat.cast_max, Rat.cast_zero]
      exact max_le ((hK_le s σ).trans (le_max_left _ _)) (le_max_right _ _)
    rw [hdepth, optEnvelopeAux_succ, hpσ, realOptEnvAux]
    simp only [List.length_append, List.length_singleton] at ih
    cases hp : p_true σ with
    | some b =>
      dsimp only; rw [Rat.cast_max]; refine max_le_max htσ ?_
      have h0 := ih (!b); have h1 := ih b
      have hmax : ((max (optEnvelopeAux (partBoolApprox e_p (s + 1))
          (fun ρ ↦ max (kasterStageRat e_d e_p s ρ) (if ρ = τ₀ then q₀ else 0))
          (s + 1 - (σ.length + 1)) (σ ++ [b]))
          (optEnvelopeAux (partBoolApprox e_p (s + 1))
            (fun ρ ↦ max (kasterStageRat e_d e_p s ρ) (if ρ = τ₀ then q₀ else 0))
            (s + 1 - (σ.length + 1)) (σ ++ [!b])) : ℚ) : ℝ) ≤
          max (realOptEnvAux p_true (fun ρ ↦ max (K ρ) (if ρ = τ₀ then (q₀ : ℝ) else 0))
            k (σ ++ [b]))
            (realOptEnvAux p_true (fun ρ ↦ max (K ρ) (if ρ = τ₀ then (q₀ : ℝ) else 0))
            k (σ ++ [!b])) := by
        rw [Rat.cast_max]; exact max_le_max h1 h0
      rw [Rat.cast_div, Rat.cast_add, Rat.cast_ofNat]
      linarith
    | none =>
      dsimp only; rw [Rat.cast_max]
      refine max_le_max htσ ?_
      rw [Rat.cast_max]
      exact max_le_max (ih false) (ih true)

private lemma eventually_forall_mem_list {α : Type*} (l : List α) {P : α → ℕ → Prop}
    (h : ∀ a ∈ l, ∀ᶠ s in Filter.atTop, P a s) :
    ∀ᶠ s in Filter.atTop, ∀ a ∈ l, P a s := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hl := ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    filter_upwards [ha, hl] with s h1 h2 x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h1
    · exact h2 x hx'

private lemma eventually_rat_le_of_eq_or_lt {u v : ℕ → ℚ} {R K d : ℝ}
    (hu : ∀ᶠ s in Filter.atTop, (u s : ℝ) ≤ R)
    (hv : Filter.Tendsto (fun s ↦ (v s : ℝ)) Filter.atTop (nhds K))
    (hcase : (R = d ∧ ∀ᶠ s in Filter.atTop, u s = v s) ∨ (R < d ∧ K = d)) :
    ∀ᶠ s in Filter.atTop, u s ≤ v s := by
  rcases hcase with ⟨_, heq⟩ | ⟨hlt, rfl⟩
  · exact heq.mono fun _ h ↦ h.le
  · filter_upwards [hu, hv.eventually (lt_mem_nhds hlt)] with s h1 h2
    exact Rat.cast_le.mp (h1.trans h2.le)

private lemma realOptEnvAux_strict_inv {e_d e_p : ℕ} {p_true : List Bool → Option Bool}
    {K d : List Bool → ℝ} {τ₀ : List Bool} {q₀ : ℚ}
    (hd : IsSupermartingale d) (hd_sided : IsOptSided p_true d)
    (hK_sm : IsSupermartingale K) (hK_sided : IsOptSided p_true K)
    (hK_le : ∀ σ, K σ ≤ d σ)
    (hK_tend : ∀ σ, Filter.Tendsto (fun s ↦ (kasterStageRat e_d e_p s σ : ℝ))
      Filter.atTop (nhds (K σ)))
    (hM_le : ∀ s σ, (kasterStageRat e_d e_p s σ : ℝ) ≤ K σ)
    (hK_τ₀ : K τ₀ < d τ₀) (hq₀ : (q₀ : ℝ) < d τ₀)
    (hp_ev : ∀ ρ ∈ wordsUpTo τ₀.length,
      ∀ᶠ s in Filter.atTop, partBoolApprox e_p (s + 1) ρ = p_true ρ) :
    ∀ (k : ℕ) (σ : List Bool), σ.length + k = τ₀.length →
      realOptEnvAux p_true (fun ρ ↦ max (K ρ) (if ρ = τ₀ then (q₀ : ℝ) else 0)) k σ ≤ d σ ∧
      (realOptEnvAux p_true (fun ρ ↦ max (K ρ) (if ρ = τ₀ then (q₀ : ℝ) else 0)) k σ = d σ →
        K σ = d σ ∧ ∀ᶠ s in Filter.atTop,
          optEnvelopeAux (partBoolApprox e_p (s + 1))
            (fun ρ ↦ max (kasterStageRat e_d e_p s ρ) (if ρ = τ₀ then q₀ else 0))
            (s + 1 - σ.length) σ = kasterStageRat e_d e_p s σ)
  | 0, σ, hlen => by
    have hσeq : σ.length = τ₀.length := by omega
    rw [realOptEnvAux]
    by_cases hστ : σ = τ₀
    · subst hστ
      have hpos : 0 < d σ := lt_of_le_of_lt (hK_sm.nonneg σ) hK_τ₀
      simp only [↓reduceIte]
      have hlt : max (max (K σ) (q₀ : ℝ)) 0 < d σ := max_lt (max_lt hK_τ₀ hq₀) hpos
      exact ⟨hlt.le, fun heq ↦ False.elim (hlt.ne heq)⟩
    · simp only [hστ, ↓reduceIte, max_eq_left (hK_sm.nonneg σ)]
      refine ⟨hK_le σ, fun hKeq ↦ ⟨hKeq, ?_⟩⟩
      refine Filter.eventually_atTop.mpr ⟨τ₀.length, fun s hs ↦ ?_⟩
      have hM_sm : IsSupermartingale (fun ρ ↦ (kasterStageRat e_d e_p s ρ : ℝ)) :=
        isSupermartingale_kasterStageRat e_d e_p s
      have hM_sided : IsOptSided (partBoolApprox e_p (s + 1))
          (fun ρ ↦ (kasterStageRat e_d e_p s ρ : ℝ)) :=
        (isOptSided_partBoolApprox_kasterStageRat e_d e_p s).of_optExtends
          (optExtends_partBoolApprox_succ e_p s)
      rw [optEnvelopeAux_congr_subtree _ (s + 1 - σ.length) σ fun ρ hpre _ ↦ by
          have hne : ρ ≠ τ₀ := by
            intro heq; rw [heq] at hpre
            exact hστ (List.IsPrefix.eq_of_length hpre hσeq)
          simp only [hne, ↓reduceIte]
          exact max_eq_left (kasterStageRat_nonneg e_d e_p s ρ),
        optEnvelopeAux_eq_of_isOptSided hM_sm hM_sided]
  | k + 1, σ, hlen => by
    let t_real := fun ρ ↦ max (K ρ) (if ρ = τ₀ then (q₀ : ℝ) else 0)
    let t_s (s : ℕ) := fun ρ ↦ max (kasterStageRat e_d e_p s ρ) (if ρ = τ₀ then q₀ else 0)
    have hσlt : σ.length < τ₀.length := by omega
    have hσne : σ ≠ τ₀ := fun h ↦ by rw [h] at hσlt; exact Nat.lt_irrefl _ hσlt
    have ht_real_σ : t_real σ = K σ := by
      simp only [t_real, hσne, ↓reduceIte, max_eq_left (hK_sm.nonneg σ)]
    have ih (c : Bool) := realOptEnvAux_strict_inv hd hd_sided hK_sm hK_sided hK_le hK_tend
      hM_le hK_τ₀ hq₀ hp_ev k (σ ++ [c])
      (by rw [List.length_append, List.length_singleton]; omega)
    have hp_ev_all : ∀ᶠ s in Filter.atTop,
        τ₀.length ≤ s ∧ ∀ ρ ∈ wordsUpTo τ₀.length, partBoolApprox e_p (s + 1) ρ = p_true ρ :=
      (Filter.eventually_ge_atTop τ₀.length).and
        (eventually_forall_mem_list (wordsUpTo τ₀.length) hp_ev)
    have hstep_ev (c : Bool) : ∀ᶠ s in Filter.atTop,
        (optEnvelopeAux (partBoolApprox e_p (s + 1)) (t_s s)
          (s + 1 - (σ.length + 1)) (σ ++ [c]) : ℝ) ≤
          realOptEnvAux p_true t_real k (σ ++ [c]) :=
      hp_ev_all.mono fun s ⟨hτs, hpeq⟩ ↦ by
        have h := kasterStep_aux_le_realOptEnvAux (q₀ := q₀) hK_sm hM_le s k hτs hpeq (σ ++ [c])
          (by rw [List.length_append, List.length_singleton]; omega)
        simpa only [List.length_append, List.length_singleton] using h
    have hp_σ_ev : ∀ᶠ s in Filter.atTop, partBoolApprox e_p (s + 1) σ = p_true σ :=
      hp_ev σ (mem_wordsUpTo_iff.mpr hσlt.le)
    rw [realOptEnvAux]
    cases hp : p_true σ with
    | some b =>
      dsimp only
      set R0 := realOptEnvAux p_true t_real k (σ ++ [!b])
      set R1 := realOptEnvAux p_true t_real k (σ ++ [b])
      have ih0 := ih (!b); have ih1 := ih b
      have hs_d := isOptSided_iff.mp hd_sided σ; rw [hp] at hs_d
      have hs_K := isOptSided_iff.mp hK_sided σ; rw [hp] at hs_K
      have hsum_d : d (σ ++ [!b]) + d (σ ++ [b]) ≤ 2 * d σ := by
        have := hd.step_le σ
        cases b <;> simp only [Bool.not_false, Bool.not_true] at this ⊢ <;> linarith
      have havg_le : (R0 + max R1 R0) / 2 ≤ d σ := by
        have hmax_le : max R1 R0 ≤ d (σ ++ [b]) := max_le ih1.1 (ih0.1.trans hs_d)
        linarith [ih0.1]
      refine ⟨max_le (by change t_real σ ≤ d σ; rw [ht_real_σ]; exact hK_le σ) havg_le,
        fun heq ↦ ?_⟩
      have hfinal (hK_σ : K σ = d σ)
          (havg_ev : ∀ᶠ s in Filter.atTop,
            ((optEnvelopeAux (partBoolApprox e_p (s + 1)) (t_s s)
                (s + 1 - (σ.length + 1)) (σ ++ [!b]) +
              max (optEnvelopeAux (partBoolApprox e_p (s + 1)) (t_s s)
                  (s + 1 - (σ.length + 1)) (σ ++ [b]))
                (optEnvelopeAux (partBoolApprox e_p (s + 1)) (t_s s)
                  (s + 1 - (σ.length + 1)) (σ ++ [!b]))) / 2 : ℚ) ≤
              kasterStageRat e_d e_p s σ) :
          K σ = d σ ∧ ∀ᶠ s in Filter.atTop,
            optEnvelopeAux (partBoolApprox e_p (s + 1)) (t_s s) (s + 1 - σ.length) σ =
              kasterStageRat e_d e_p s σ := by
        refine ⟨hK_σ, ?_⟩
        filter_upwards [hp_σ_ev, havg_ev, Filter.eventually_ge_atTop τ₀.length]
          with s hps hle hτs
        have hdepth : s + 1 - σ.length = (s + 1 - (σ.length + 1)) + 1 := by omega
        rw [hdepth, optEnvelopeAux_succ, hps, hp]
        dsimp only
        have ht_s_eq : t_s s σ = kasterStageRat e_d e_p s σ := by
          simp only [t_s, hσne, ↓reduceIte, max_eq_left (kasterStageRat_nonneg e_d e_p s σ)]
        rw [ht_s_eq, max_eq_left hle]
      rcases lt_or_eq_of_le havg_le with hlt | havg_eq
      · have hK_σ : K σ = d σ := by
          change max (t_real σ) ((R0 + max R1 R0) / 2) = d σ at heq
          rw [ht_real_σ] at heq
          rcases max_eq_iff.mp heq with ⟨hK_eq, _⟩ | ⟨havg_eq, _⟩
          · exact hK_eq
          · exact False.elim (hlt.ne havg_eq)
        refine hfinal hK_σ ?_
        have hM_tend := (hK_tend σ).eventually (lt_mem_nhds (by rwa [hK_σ]))
        filter_upwards [hstep_ev (!b), hstep_ev b, hM_tend] with s h0 h1 hM
        refine (Rat.cast_le (K := ℝ)).mp ?_
        have hmax : ((max (optEnvelopeAux (partBoolApprox e_p (s + 1)) (t_s s)
            (s + 1 - (σ.length + 1)) (σ ++ [b]))
            (optEnvelopeAux (partBoolApprox e_p (s + 1)) (t_s s)
              (s + 1 - (σ.length + 1)) (σ ++ [!b])) : ℚ) : ℝ) ≤ max R1 R0 := by
          rw [Rat.cast_max]; exact max_le_max h1 h0
        rw [Rat.cast_div, Rat.cast_add, Rat.cast_ofNat]
        linarith
      · have hR0_le : R0 ≤ d (σ ++ [!b]) := ih0.1
        have hR1_le : R1 ≤ d (σ ++ [b]) := ih1.1
        have hmax_le' : max R1 R0 ≤ d (σ ++ [b]) := max_le hR1_le (hR0_le.trans hs_d)
        have hR0_eq : R0 = d (σ ++ [!b]) := by linarith [le_max_right R1 R0]
        have hmax_eq : max R1 R0 = d (σ ++ [b]) := by linarith
        have hsum_d_eq : d (σ ++ [!b]) + d (σ ++ [b]) = 2 * d σ := by
          linarith [le_max_right R1 R0]
        obtain ⟨hK0, h0_ev⟩ := ih0.2 hR0_eq
        have hc0_ev : ∀ᶠ s in Filter.atTop,
            optEnvelopeAux (partBoolApprox e_p (s + 1)) (t_s s)
              (s + 1 - (σ.length + 1)) (σ ++ [!b]) =
            kasterStageRat e_d e_p s (σ ++ [!b]) := by
          simpa only [List.length_append, List.length_singleton] using h0_ev
        have hK1 : K (σ ++ [b]) = d (σ ++ [b]) ∧
            ((R1 = d (σ ++ [b]) ∧ ∀ᶠ s in Filter.atTop,
                optEnvelopeAux (partBoolApprox e_p (s + 1)) (t_s s)
                  (s + 1 - (σ.length + 1)) (σ ++ [b]) =
                  kasterStageRat e_d e_p s (σ ++ [b])) ∨
              (R1 < d (σ ++ [b]) ∧ K (σ ++ [b]) = d (σ ++ [b]))) := by
          rcases lt_or_eq_of_le ih1.1 with hR1_lt | hR1_eq
          · have hdb : d (σ ++ [!b]) = d (σ ++ [b]) := by
              rcases max_eq_iff.mp hmax_eq with ⟨h1, _⟩ | ⟨h0, _⟩
              · exact False.elim (hR1_lt.ne h1)
              · exact le_antisymm hs_d (by linarith)
            have hK1_eq : K (σ ++ [b]) = d (σ ++ [b]) :=
              le_antisymm (hK_le _) (by linarith [hs_K, hK0, hdb])
            exact ⟨hK1_eq, Or.inr ⟨hR1_lt, hK1_eq⟩⟩
          · obtain ⟨hK1_eq, h1_ev⟩ := ih1.2 hR1_eq
            refine ⟨hK1_eq, Or.inl ⟨hR1_eq, ?_⟩⟩
            simpa only [List.length_append, List.length_singleton] using h1_ev
        have hK_σ : K σ = d σ := by
          have hsum_K : K (σ ++ [!b]) + K (σ ++ [b]) ≤ 2 * K σ := by
            have := hK_sm.step_le σ
            cases b <;> simp only [Bool.not_false, Bool.not_true] at this ⊢ <;> linarith
          linarith [hK_le σ, hK1.1]
        have hc1_le_ev := eventually_rat_le_of_eq_or_lt (hstep_ev b) (hK_tend (σ ++ [b])) hK1.2
        refine hfinal hK_σ ?_
        filter_upwards [hp_σ_ev, hc0_ev, hc1_le_ev] with s hps hc0 hc1
        have hM_sided : IsOptSided (partBoolApprox e_p (s + 1))
            (fun ρ ↦ (kasterStageRat e_d e_p s ρ : ℝ)) :=
          (isOptSided_partBoolApprox_kasterStageRat e_d e_p s).of_optExtends
            (optExtends_partBoolApprox_succ e_p s)
        have hMs_b :
            kasterStageRat e_d e_p s (σ ++ [!b]) ≤ kasterStageRat e_d e_p s (σ ++ [b]) := by
          have hs := isOptSided_iff.mp hM_sided σ
          rw [hps, hp] at hs
          exact Rat.cast_le.mp hs
        have hstep_M : ((kasterStageRat e_d e_p s (σ ++ [!b]) +
            kasterStageRat e_d e_p s (σ ++ [b])) / 2 : ℚ) ≤ kasterStageRat e_d e_p s σ := by
          refine (Rat.cast_le (K := ℝ)).mp ?_
          have hst := (isSupermartingale_kasterStageRat e_d e_p s).step_le σ
          push_cast
          cases b <;> simp only [Bool.not_false, Bool.not_true] at hst ⊢ <;> linarith
        rw [hc0]
        have hmax : max (optEnvelopeAux (partBoolApprox e_p (s + 1)) (t_s s)
            (s + 1 - (σ.length + 1)) (σ ++ [b])) (kasterStageRat e_d e_p s (σ ++ [!b])) ≤
            kasterStageRat e_d e_p s (σ ++ [b]) := max_le hc1 hMs_b
        linarith
    | none =>
      dsimp only
      set Rf := realOptEnvAux p_true t_real k (σ ++ [false])
      set Rt := realOptEnvAux p_true t_real k (σ ++ [true])
      have ihf := ih false; have iht := ih true
      have hs_d := isOptSided_iff.mp hd_sided σ; rw [hp] at hs_d
      have hs_K := isOptSided_iff.mp hK_sided σ; rw [hp] at hs_K
      have hdf_le : d (σ ++ [false]) ≤ d σ := by linarith [hd.step_le σ]
      have hdt_le : d (σ ++ [true]) ≤ d σ := by linarith [hd.step_le σ]
      have hmax_le : max Rf Rt ≤ d σ := max_le (ihf.1.trans hdf_le) (iht.1.trans hdt_le)
      refine ⟨max_le (by change t_real σ ≤ d σ; rw [ht_real_σ]; exact hK_le σ) hmax_le,
        fun heq ↦ ?_⟩
      have hfinal (hK_σ : K σ = d σ)
          (hmax_ev : ∀ᶠ s in Filter.atTop,
            max (optEnvelopeAux (partBoolApprox e_p (s + 1)) (t_s s)
                (s + 1 - (σ.length + 1)) (σ ++ [false]))
              (optEnvelopeAux (partBoolApprox e_p (s + 1)) (t_s s)
                (s + 1 - (σ.length + 1)) (σ ++ [true])) ≤
              kasterStageRat e_d e_p s σ) :
          K σ = d σ ∧ ∀ᶠ s in Filter.atTop,
            optEnvelopeAux (partBoolApprox e_p (s + 1)) (t_s s) (s + 1 - σ.length) σ =
              kasterStageRat e_d e_p s σ := by
        refine ⟨hK_σ, ?_⟩
        filter_upwards [hp_σ_ev, hmax_ev, Filter.eventually_ge_atTop τ₀.length]
          with s hps hle hτs
        have hdepth : s + 1 - σ.length = (s + 1 - (σ.length + 1)) + 1 := by omega
        rw [hdepth, optEnvelopeAux_succ, hps, hp]
        dsimp only
        have ht_s_eq : t_s s σ = kasterStageRat e_d e_p s σ := by
          simp only [t_s, hσne, ↓reduceIte, max_eq_left (kasterStageRat_nonneg e_d e_p s σ)]
        rw [ht_s_eq, max_eq_left hle]
      rcases lt_or_eq_of_le hmax_le with hlt | hmax_eq
      · have hK_σ : K σ = d σ := by
          change max (t_real σ) (max Rf Rt) = d σ at heq
          rw [ht_real_σ] at heq
          rcases max_eq_iff.mp heq with ⟨hK_eq, _⟩ | ⟨hmax_eq, _⟩
          · exact hK_eq
          · exact False.elim (hlt.ne hmax_eq)
        refine hfinal hK_σ ?_
        have hM_tend := (hK_tend σ).eventually (lt_mem_nhds (by rwa [hK_σ]))
        filter_upwards [hstep_ev false, hstep_ev true, hM_tend] with s hf ht hM
        refine (Rat.cast_le (K := ℝ)).mp ?_
        rw [Rat.cast_max]
        exact (max_le_max hf ht).trans hM.le
      · have hd_eq : d (σ ++ [false]) = d σ ∧ d (σ ++ [true]) = d σ := by
          rcases max_eq_iff.mp hmax_eq with ⟨hf, _⟩ | ⟨ht, _⟩
          · have : d (σ ++ [false]) = d σ := le_antisymm hdf_le (hf ▸ ihf.1)
            exact ⟨this, hs_d.symm.trans this⟩
          · have : d (σ ++ [true]) = d σ := le_antisymm hdt_le (ht ▸ iht.1)
            exact ⟨hs_d.trans this, this⟩
        have hK_children : K (σ ++ [false]) = d (σ ++ [false]) ∧
            K (σ ++ [true]) = d (σ ++ [true]) := by
          rcases max_eq_iff.mp hmax_eq with ⟨hf, _⟩ | ⟨ht, _⟩
          · obtain ⟨hKf, _⟩ := ihf.2 (hf.trans hd_eq.1.symm)
            have hKt : K (σ ++ [true]) = d (σ ++ [true]) :=
              le_antisymm (hK_le _) (by linarith [hs_K, hKf, hd_eq.1, hd_eq.2])
            exact ⟨hKf, hKt⟩
          · obtain ⟨hKt, _⟩ := iht.2 (ht.trans hd_eq.2.symm)
            have hKf : K (σ ++ [false]) = d (σ ++ [false]) :=
              le_antisymm (hK_le _) (by linarith [hs_K, hKt, hd_eq.1, hd_eq.2])
            exact ⟨hKf, hKt⟩
        have hK_σ : K σ = d σ := by
          have := hK_sm.step_le σ
          linarith [hK_le σ, hK_children.1, hK_children.2, hd_eq.1, hd_eq.2]
        have hcf_ev : ∀ᶠ s in Filter.atTop,
            optEnvelopeAux (partBoolApprox e_p (s + 1)) (t_s s)
              (s + 1 - (σ.length + 1)) (σ ++ [false]) ≤
            kasterStageRat e_d e_p s (σ ++ [false]) := by
          refine eventually_rat_le_of_eq_or_lt (d := d (σ ++ [false]))
            (hstep_ev false) (hK_tend (σ ++ [false])) ?_
          rcases lt_or_eq_of_le ihf.1 with hlt | heq'
          · exact Or.inr ⟨hlt, hK_children.1⟩
          · refine Or.inl ⟨heq', ?_⟩
            simpa only [List.length_append, List.length_singleton] using (ihf.2 heq').2
        have hct_ev : ∀ᶠ s in Filter.atTop,
            optEnvelopeAux (partBoolApprox e_p (s + 1)) (t_s s)
              (s + 1 - (σ.length + 1)) (σ ++ [true]) ≤
            kasterStageRat e_d e_p s (σ ++ [true]) := by
          refine eventually_rat_le_of_eq_or_lt (d := d (σ ++ [true]))
            (hstep_ev true) (hK_tend (σ ++ [true])) ?_
          rcases lt_or_eq_of_le iht.1 with hlt | heq'
          · exact Or.inr ⟨hlt, hK_children.2⟩
          · refine Or.inl ⟨heq', ?_⟩
            simpa only [List.length_append, List.length_singleton] using (iht.2 heq').2
        refine hfinal hK_σ ?_
        filter_upwards [hp_σ_ev, hcf_ev, hct_ev] with s hps hcf hct
        have hM_sided : IsOptSided (partBoolApprox e_p (s + 1))
            (fun ρ ↦ (kasterStageRat e_d e_p s ρ : ℝ)) :=
          (isOptSided_partBoolApprox_kasterStageRat e_d e_p s).of_optExtends
            (optExtends_partBoolApprox_succ e_p s)
        have hMs_eq : kasterStageRat e_d e_p s (σ ++ [false]) =
            kasterStageRat e_d e_p s (σ ++ [true]) := by
          have hs := isOptSided_iff.mp hM_sided σ
          rw [hps, hp] at hs
          exact Rat.cast_inj.mp hs
        have hMs_le :
            kasterStageRat e_d e_p s (σ ++ [false]) ≤ kasterStageRat e_d e_p s σ := by
          refine (Rat.cast_le (K := ℝ)).mp ?_
          have hst := (isSupermartingale_kasterStageRat e_d e_p s).step_le σ
          have : (kasterStageRat e_d e_p s (σ ++ [false]) : ℝ) =
              (kasterStageRat e_d e_p s (σ ++ [true]) : ℝ) := by exact_mod_cast hMs_eq
          linarith
        exact max_le (hcf.trans hMs_le) (hct.trans (hMs_eq ▸ hMs_le))

private lemma eventually_kasterCand_le_superEnvelope {e_d e_p : ℕ}
    {p_true : List Bool → Option Bool} {K d : List Bool → ℝ} {τ₀ : List Bool} {q₀ : ℚ}
    (hd : IsSupermartingale d) (hd_sided : IsOptSided p_true d)
    (hK_sm : IsSupermartingale K) (hK_sided : IsOptSided p_true K)
    (hK_le : ∀ σ, K σ ≤ d σ)
    (hK_tend : ∀ σ, Filter.Tendsto (fun s ↦ (kasterStageRat e_d e_p s σ : ℝ))
      Filter.atTop (nhds (K σ)))
    (hM_le : ∀ s σ, (kasterStageRat e_d e_p s σ : ℝ) ≤ K σ)
    (hK_τ₀ : K τ₀ < d τ₀) (hq₀ : (q₀ : ℝ) < d τ₀)
    (hd_tend : ∀ σ, Filter.Tendsto (fun s ↦ (superEnvelope (trimmedBetList e_d s) σ : ℝ))
      Filter.atTop (nhds (d σ)))
    (hp_ev : ∀ ρ ∈ wordsUpTo τ₀.length,
      ∀ᶠ s in Filter.atTop, partBoolApprox e_p (s + 1) ρ = p_true ρ)
    (τ : List Bool) (hτ : τ ∈ wordsUpTo τ₀.length) :
    ∀ᶠ s in Filter.atTop,
      optEnvelope (partBoolApprox e_p (s + 1))
        (fun ρ ↦ max (kasterStageRat e_d e_p s ρ) (if ρ = τ₀ then q₀ else 0)) (s + 1) τ ≤
        superEnvelope (trimmedBetList e_d s) τ := by
  let t_real := fun ρ ↦ max (K ρ) (if ρ = τ₀ then (q₀ : ℝ) else 0)
  let t_s (s : ℕ) := fun ρ ↦ max (kasterStageRat e_d e_p s ρ) (if ρ = τ₀ then q₀ else 0)
  have hτ_len : τ.length ≤ τ₀.length := mem_wordsUpTo_iff.mp hτ
  have hp_ev_all : ∀ᶠ s in Filter.atTop,
      τ₀.length ≤ s ∧ ∀ ρ ∈ wordsUpTo τ₀.length, partBoolApprox e_p (s + 1) ρ = p_true ρ :=
    (Filter.eventually_ge_atTop τ₀.length).and
      (eventually_forall_mem_list (wordsUpTo τ₀.length) hp_ev)
  rcases list_eq_nil_or_append_singleton τ with rfl | ⟨ρ, c, rfl⟩
  · have hinv := realOptEnvAux_strict_inv hd hd_sided hK_sm hK_sided hK_le hK_tend hM_le hK_τ₀ hq₀
      hp_ev τ₀.length [] (by simp)
    rcases lt_or_eq_of_le hinv.1 with hlt | heq
    · have hd_ev := (hd_tend []).eventually (lt_mem_nhds hlt)
      filter_upwards [hp_ev_all, hd_ev] with s ⟨hτs, hpeq⟩ hd_s
      rw [optEnvelope_nil]
      have haux := kasterStep_aux_le_realOptEnvAux (q₀ := q₀) hK_sm hM_le s τ₀.length
        hτs hpeq [] (by simp)
      simp only [List.length_nil, Nat.sub_zero] at haux
      exact Rat.cast_le.mp (haux.trans hd_s.le)
    · have hs_eq := (hinv.2 heq).2
      simp only [List.length_nil, Nat.sub_zero] at hs_eq
      filter_upwards [hs_eq] with s hs
      rw [optEnvelope_nil]
      change optEnvelopeAux (partBoolApprox e_p (s + 1)) (t_s s) (s + 1) [] ≤ _
      rw [hs]
      exact kasterStageRat_le_superEnvelope e_d e_p s []
  · have hρlt : ρ.length < τ₀.length := by
      rw [List.length_append, List.length_singleton] at hτ_len; omega
    have hp_ρ_ev := hp_ev ρ (mem_wordsUpTo_iff.mpr hρlt.le)
    have hinv (x : Bool) := realOptEnvAux_strict_inv hd hd_sided hK_sm hK_sided hK_le hK_tend
      hM_le hK_τ₀ hq₀ hp_ev (τ₀.length - (ρ.length + 1)) (ρ ++ [x])
      (by rw [List.length_append, List.length_singleton]; omega)
    have hstep (x : Bool) : ∀ᶠ s in Filter.atTop,
        (optEnvelopeAux (partBoolApprox e_p (s + 1)) (t_s s)
          (s + 1 - (ρ.length + 1)) (ρ ++ [x]) : ℝ) ≤
        realOptEnvAux p_true t_real (τ₀.length - (ρ.length + 1)) (ρ ++ [x]) :=
      hp_ev_all.mono fun s ⟨hτs, hpeq⟩ ↦ by
        have h := kasterStep_aux_le_realOptEnvAux (q₀ := q₀) hK_sm hM_le s
          (τ₀.length - (ρ.length + 1)) hτs hpeq (ρ ++ [x])
          (by rw [List.length_append, List.length_singleton]; omega)
        simpa only [List.length_append, List.length_singleton] using h
    have hs_d := isOptSided_iff.mp hd_sided ρ
    have hs_K := isOptSided_iff.mp hK_sided ρ
    cases hp : p_true ρ with
    | some b =>
      rw [hp] at hs_d hs_K
      by_cases hcb : c = b
      · subst hcb
        set Rc := realOptEnvAux p_true t_real (τ₀.length - (ρ.length + 1)) (ρ ++ [c])
        set Rnc := realOptEnvAux p_true t_real (τ₀.length - (ρ.length + 1)) (ρ ++ [!c])
        have hmax_le : max Rc Rnc ≤ d (ρ ++ [c]) := max_le (hinv c).1 ((hinv (!c)).1.trans hs_d)
        rcases lt_or_eq_of_le hmax_le with hlt | hmax_eq
        · have hd_ev := (hd_tend (ρ ++ [c])).eventually (lt_mem_nhds hlt)
          filter_upwards [hp_ρ_ev, hstep c, hstep (!c), hd_ev,
            Filter.eventually_ge_atTop τ₀.length] with s hps hsc hsnc hd_s hτs
          rw [optEnvelope_append_singleton _ _ (by omega) c, hps, hp]
          simp only [↓reduceIte]
          have hle_R : ((max (optEnvelopeAux (partBoolApprox e_p (s + 1)) (t_s s)
              (s + 1 - (ρ.length + 1)) (ρ ++ [c]))
              (optEnvelopeAux (partBoolApprox e_p (s + 1)) (t_s s)
                (s + 1 - (ρ.length + 1)) (ρ ++ [!c])) : ℚ) : ℝ) ≤ max Rc Rnc := by
            rw [Rat.cast_max]; exact max_le_max hsc hsnc
          exact Rat.cast_le.mp (hle_R.trans hd_s.le)
        · have hKc : K (ρ ++ [c]) = d (ρ ++ [c]) := by
            rcases max_eq_iff.mp hmax_eq with ⟨h1, _⟩ | ⟨h2, _⟩
            · exact ((hinv c).2 h1).1
            · have hdc : d (ρ ++ [!c]) = d (ρ ++ [c]) := le_antisymm hs_d (h2 ▸ (hinv (!c)).1)
              have hKnc := ((hinv (!c)).2 (h2.trans hdc.symm)).1
              exact le_antisymm (hK_le _) (by linarith)
          have hrc_ev : ∀ᶠ s in Filter.atTop,
              optEnvelopeAux (partBoolApprox e_p (s + 1)) (t_s s)
                (s + 1 - (ρ.length + 1)) (ρ ++ [c]) ≤ kasterStageRat e_d e_p s (ρ ++ [c]) := by
            refine eventually_rat_le_of_eq_or_lt (d := d (ρ ++ [c]))
              (hstep c) (hK_tend (ρ ++ [c])) ?_
            rcases lt_or_eq_of_le (hinv c).1 with hlt | heq
            · exact Or.inr ⟨hlt, hKc⟩
            · exact Or.inl ⟨heq, by
                simpa only [List.length_append, List.length_singleton] using ((hinv c).2 heq).2⟩
          have hrnc_ev : ∀ᶠ s in Filter.atTop,
              optEnvelopeAux (partBoolApprox e_p (s + 1)) (t_s s)
                (s + 1 - (ρ.length + 1)) (ρ ++ [!c]) ≤
                kasterStageRat e_d e_p s (ρ ++ [c]) := by
            rcases lt_or_eq_of_le (hinv (!c)).1 with hlt | heq
            · exact eventually_rat_le_of_eq_or_lt (hstep (!c)) (hK_tend (ρ ++ [c]))
                (Or.inr ⟨lt_of_lt_of_le hlt hs_d, hKc⟩)
            · have hbase := ((hinv (!c)).2 heq).2
              simp only [List.length_append, List.length_singleton] at hbase
              filter_upwards [hbase, hp_ρ_ev] with s hs_eq hps
              have hM_sided : IsOptSided (partBoolApprox e_p (s + 1))
                  (fun τ ↦ (kasterStageRat e_d e_p s τ : ℝ)) :=
                (isOptSided_partBoolApprox_kasterStageRat e_d e_p s).of_optExtends
                  (optExtends_partBoolApprox_succ e_p s)
              have hMs_le : kasterStageRat e_d e_p s (ρ ++ [!c]) ≤
                  kasterStageRat e_d e_p s (ρ ++ [c]) := by
                have hs := isOptSided_iff.mp hM_sided ρ
                rw [hps, hp] at hs
                exact Rat.cast_le.mp hs
              change optEnvelopeAux (partBoolApprox e_p (s + 1)) (t_s s)
                  (s + 1 - (ρ.length + 1)) (ρ ++ [!c]) ≤ _
              rw [hs_eq]
              exact hMs_le
          filter_upwards [hp_ρ_ev, hrc_ev, hrnc_ev, Filter.eventually_ge_atTop τ₀.length]
            with s hps hrc hrnc hτs
          rw [optEnvelope_append_singleton _ _ (by omega) c, hps, hp]
          simp only [↓reduceIte]
          exact (max_le hrc hrnc).trans (kasterStageRat_le_superEnvelope e_d e_p s (ρ ++ [c]))
      · have hne_c : c = !b := by cases c <;> cases b <;> simp_all
        subst hne_c
        rcases lt_or_eq_of_le (hinv (!b)).1 with hlt | heq
        · have hd_ev := (hd_tend (ρ ++ [!b])).eventually (lt_mem_nhds hlt)
          filter_upwards [hp_ρ_ev, hstep (!b), hd_ev, Filter.eventually_ge_atTop τ₀.length]
            with s hps hsnb hd_s hτs
          rw [optEnvelope_append_singleton _ _ (by omega) (!b), hps, hp]
          simp only [hcb, ↓reduceIte]
          exact Rat.cast_le.mp (hsnb.trans hd_s.le)
        · have hbase := ((hinv (!b)).2 heq).2
          simp only [List.length_append, List.length_singleton] at hbase
          filter_upwards [hp_ρ_ev, hbase, Filter.eventually_ge_atTop τ₀.length]
            with s hps hs_eq hτs
          rw [optEnvelope_append_singleton _ _ (by omega) (!b), hps, hp]
          simp only [hcb, ↓reduceIte]
          change optEnvelopeAux (partBoolApprox e_p (s + 1)) (t_s s)
              (s + 1 - (ρ.length + 1)) (ρ ++ [!b]) ≤ _
          rw [hs_eq]
          exact kasterStageRat_le_superEnvelope e_d e_p s (ρ ++ [!b])
    | none =>
      rw [hp] at hs_d hs_K
      set Rf := realOptEnvAux p_true t_real (τ₀.length - (ρ.length + 1)) (ρ ++ [false])
      set Rt := realOptEnvAux p_true t_real (τ₀.length - (ρ.length + 1)) (ρ ++ [true])
      have hdc : d (ρ ++ [false]) = d (ρ ++ [c]) ∧ d (ρ ++ [true]) = d (ρ ++ [c]) := by
        cases c <;> exact ⟨by simp [hs_d], by simp [hs_d]⟩
      have hmax_le : max Rf Rt ≤ d (ρ ++ [c]) :=
        max_le ((hinv false).1.trans hdc.1.le) ((hinv true).1.trans hdc.2.le)
      rcases lt_or_eq_of_le hmax_le with hlt | hmax_eq
      · have hd_ev := (hd_tend (ρ ++ [c])).eventually (lt_mem_nhds hlt)
        filter_upwards [hp_ρ_ev, hstep false, hstep true, hd_ev,
          Filter.eventually_ge_atTop τ₀.length] with s hps hsf hst hd_s hτs
        rw [optEnvelope_append_singleton _ _ (by omega) c, hps, hp]
        dsimp only
        have hle_R : ((max (optEnvelopeAux (partBoolApprox e_p (s + 1)) (t_s s)
            (s + 1 - (ρ.length + 1)) (ρ ++ [false]))
            (optEnvelopeAux (partBoolApprox e_p (s + 1)) (t_s s)
              (s + 1 - (ρ.length + 1)) (ρ ++ [true])) : ℚ) : ℝ) ≤ max Rf Rt := by
          rw [Rat.cast_max]; exact max_le_max hsf hst
        exact Rat.cast_le.mp (hle_R.trans hd_s.le)
      · have hKc :
            K (ρ ++ [false]) = d (ρ ++ [false]) ∧ K (ρ ++ [true]) = d (ρ ++ [true]) := by
          rcases max_eq_iff.mp hmax_eq with ⟨hf, _⟩ | ⟨ht, _⟩
          · have hKf := ((hinv false).2 (hf.trans hdc.1.symm)).1
            exact ⟨hKf, by linarith⟩
          · have hKt := ((hinv true).2 (ht.trans hdc.2.symm)).1
            exact ⟨by linarith, hKt⟩
        have hrf_ev : ∀ᶠ s in Filter.atTop,
            optEnvelopeAux (partBoolApprox e_p (s + 1)) (t_s s)
              (s + 1 - (ρ.length + 1)) (ρ ++ [false]) ≤
            kasterStageRat e_d e_p s (ρ ++ [false]) := by
          refine eventually_rat_le_of_eq_or_lt (d := d (ρ ++ [false]))
            (hstep false) (hK_tend (ρ ++ [false])) ?_
          rcases lt_or_eq_of_le (hinv false).1 with hlt | heq
          · exact Or.inr ⟨hlt, hKc.1⟩
          · exact Or.inl ⟨heq, by
              simpa only [List.length_append, List.length_singleton] using
                ((hinv false).2 heq).2⟩
        have hrt_ev : ∀ᶠ s in Filter.atTop,
            optEnvelopeAux (partBoolApprox e_p (s + 1)) (t_s s)
              (s + 1 - (ρ.length + 1)) (ρ ++ [true]) ≤
            kasterStageRat e_d e_p s (ρ ++ [true]) := by
          refine eventually_rat_le_of_eq_or_lt (d := d (ρ ++ [true]))
            (hstep true) (hK_tend (ρ ++ [true])) ?_
          rcases lt_or_eq_of_le (hinv true).1 with hlt | heq
          · exact Or.inr ⟨hlt, hKc.2⟩
          · exact Or.inl ⟨heq, by
              simpa only [List.length_append, List.length_singleton] using
                ((hinv true).2 heq).2⟩
        filter_upwards [hp_ρ_ev, hrf_ev, hrt_ev, Filter.eventually_ge_atTop τ₀.length]
          with s hps hrf hrt hτs
        rw [optEnvelope_append_singleton _ _ (by omega) c, hps, hp]
        dsimp only
        have hM_sided : IsOptSided (partBoolApprox e_p (s + 1))
            (fun τ ↦ (kasterStageRat e_d e_p s τ : ℝ)) :=
          (isOptSided_partBoolApprox_kasterStageRat e_d e_p s).of_optExtends
            (optExtends_partBoolApprox_succ e_p s)
        have hMs_eq : kasterStageRat e_d e_p s (ρ ++ [false]) =
            kasterStageRat e_d e_p s (ρ ++ [true]) := by
          have hs := isOptSided_iff.mp hM_sided ρ
          rw [hps, hp] at hs
          exact Rat.cast_inj.mp hs
        have hle_c : max (optEnvelopeAux (partBoolApprox e_p (s + 1)) (t_s s)
              (s + 1 - (ρ.length + 1)) (ρ ++ [false]))
            (optEnvelopeAux (partBoolApprox e_p (s + 1)) (t_s s)
              (s + 1 - (ρ.length + 1)) (ρ ++ [true])) ≤ kasterStageRat e_d e_p s (ρ ++ [c]) := by
          cases c <;> [exact max_le hrf (hrt.trans hMs_eq.symm.le);
            exact max_le (hrf.trans hMs_eq.le) hrt]
        exact hle_c.trans (kasterStageRat_le_superEnvelope e_d e_p s (ρ ++ [c]))

/-- **Universal enumeration of kastergales**: every kastergale `d` with `d [] ≤ 1` equals
`enumCEKastergale e_d e_p` for some `e_d e_p : ℕ`. -/
theorem exists_enumCEKastergale_eq_of_nil_le_one {d : List Bool → ℝ}
    (hd : IsKastergale d) (hnil : d [] ≤ 1) :
    ∃ e_d e_p : ℕ, ∀ σ : List Bool, enumCEKastergale e_d e_p σ = d σ := by
  classical
  obtain ⟨hd_ce, hp⟩ := isKastergale_iff.mp hd
  obtain ⟨e_d, he_d⟩ := exists_enumCESupermartingale_eq_of_nil_le_one hd_ce hnil
  obtain ⟨p_part, hp_partrec, hp_sided⟩ := isPartiallyComputablySided_iff.mp hp
  let f : ℕ →. ℕ := fun n ↦ (p_part (binaryWordEquiv n)).map Encodable.encode
  have hf_partrec : Nat.Partrec f := Partrec.nat_iff.mp <|
    Partrec.map (hp_partrec.comp computable_binaryWordEquiv)
      (Primrec.encode.to_comp.comp Computable.snd).to₂
  obtain ⟨c_p, hc_p⟩ := Nat.Partrec.Code.exists_code.mp hf_partrec
  let e_p := Encodable.encode c_p
  have hcode_eq : Denumerable.ofNat Nat.Partrec.Code e_p = c_p := Denumerable.ofNat_encode c_p
  have hpart_eq : ∀ σ : List Bool, partBoolCode e_p σ = p_part σ := fun σ ↦ by
    apply Part.ext; intro b
    simp only [partBoolCode_def, hcode_eq, hc_p, f, binaryWordEquiv.apply_symm_apply,
      Part.mem_bind_iff, Part.mem_map_iff, Part.mem_ofOption]
    refine ⟨?_, fun hb ↦ ⟨Encodable.encode b, ⟨b, hb, rfl⟩, Encodable.encodek b⟩⟩
    rintro ⟨k, ⟨b', hb', rfl⟩, hdec⟩
    rw [Encodable.encodek] at hdec
    cases hdec
    exact hb'
  let p_true (σ : List Bool) : Option Bool :=
    if h : (p_part σ).Dom then some ((p_part σ).get h) else none
  have hd_sided : IsOptSided p_true d := by
    rw [isOptSided_iff]
    intro σ
    dsimp only [p_true]
    split_ifs with hdom
    · exact (isPSided_iff.mp hp_sided σ).1 _ (Part.get_mem hdom)
    · exact (isPSided_iff.mp hp_sided σ).2 hdom
  let K := enumCEKastergale e_d e_p
  have hK_sm : IsSupermartingale K := isSupermartingale_enumCEKastergale e_d e_p
  have hK_sided : IsOptSided p_true K := by
    have hps := isPSided_partBoolCode_enumCEKastergale e_d e_p
    rw [isOptSided_iff]
    intro σ
    dsimp only [p_true]
    split_ifs with hdom
    · exact (isPSided_iff.mp hps σ).1 _ (by rw [hpart_eq]; exact Part.get_mem hdom)
    · exact (isPSided_iff.mp hps σ).2 (by rw [hpart_eq]; exact hdom)
  have hK_le : ∀ σ : List Bool, K σ ≤ d σ := fun σ ↦ by
    dsimp only [K]
    rw [← he_d σ, enumCEKastergale_def]
    exact ciSup_le fun s ↦
      (Rat.cast_le.mpr (kasterStageRat_le_superEnvelope e_d e_p s σ)).trans
        (le_enumCESupermartingale e_d s σ)
  have hK_tend : ∀ σ : List Bool,
      Filter.Tendsto (fun s ↦ (kasterStageRat e_d e_p s σ : ℝ)) Filter.atTop (nhds (K σ)) :=
    tendsto_kasterStageRat e_d e_p
  have hM_le : ∀ s σ, (kasterStageRat e_d e_p s σ : ℝ) ≤ K σ := le_enumCEKastergale e_d e_p
  have hd_tend : ∀ σ : List Bool,
      Filter.Tendsto (fun s ↦ (superEnvelope (trimmedBetList e_d s) σ : ℝ))
        Filter.atTop (nhds (d σ)) := fun σ ↦ by
    simpa only [he_d σ] using tendsto_superEnvelope_trimmedBetList e_d σ
  have hp_ev : ∀ ρ : List Bool,
      ∀ᶠ s in Filter.atTop, partBoolApprox e_p (s + 1) ρ = p_true ρ := fun ρ ↦ by
    dsimp only [p_true]
    split_ifs with hdom
    · obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp
        (eventually_partBoolApprox_eq_some_of_mem
          (by rw [hpart_eq]; exact Part.get_mem hdom))
      exact Filter.eventually_atTop.mpr ⟨s₀, fun s hs ↦ hs₀ (s + 1) (by omega)⟩
    · exact Filter.Eventually.of_forall fun s ↦
        partBoolApprox_eq_none_of_not_dom (by rw [hpart_eq]; exact hdom) (s + 1)
  refine ⟨e_d, e_p, fun τ₀ ↦ le_antisymm (hK_le τ₀) ?_⟩
  by_contra! hK_τ₀
  obtain ⟨q₀, hq₀_gt, hq₀_lt⟩ := exists_rat_btwn hK_τ₀
  obtain ⟨m, hm⟩ := stageBetPair_surjective (τ₀, q₀)
  have hcand_ev := eventually_forall_mem_list (wordsUpTo τ₀.length) fun τ hτ ↦
    eventually_kasterCand_le_superEnvelope hd_ce.isSupermartingale hd_sided hK_sm hK_sided hK_le
      hK_tend hM_le hK_τ₀ hq₀_lt hd_tend (fun ρ _ ↦ hp_ev ρ) τ hτ
  obtain ⟨S₀, hS₀⟩ := Filter.eventually_atTop.mp hcand_ev
  let s := Nat.pair (max S₀ τ₀.length) m
  have hs_S₀ : S₀ ≤ s := (le_max_left S₀ τ₀.length).trans (Nat.left_le_pair _ _)
  have hs_len : τ₀.length ≤ s := (le_max_right S₀ τ₀.length).trans (Nat.left_le_pair _ _)
  have hpair : stageBetPair s.unpair.2 = (τ₀, q₀) := by simp [s, hm]
  let prev := kasterStageRat e_d e_p s
  let p' := partBoolApprox e_p (s + 1)
  let cand := optEnvelope p' (fun ρ ↦ max (prev ρ) (if ρ = τ₀ then q₀ else 0)) (s + 1)
  have hacc_words : ∀ τ ∈ wordsUpTo (s + 1),
      cand τ ≤ superEnvelope (trimmedBetList e_d s) τ := fun τ hτ ↦ by
    by_cases hτ_le : τ.length ≤ τ₀.length
    · exact hS₀ s hs_S₀ τ (mem_wordsUpTo_iff.mpr hτ_le)
    · have hτ_gt : τ₀.length < τ.length := not_le.mp hτ_le
      have hM_sm : IsSupermartingale (fun ρ ↦ (prev ρ : ℝ)) :=
        isSupermartingale_kasterStageRat e_d e_p s
      have hM_sided : IsOptSided p' (fun ρ ↦ (prev ρ : ℝ)) :=
        (isOptSided_partBoolApprox_kasterStageRat e_d e_p s).of_optExtends
          (optExtends_partBoolApprox_succ e_p s)
      have heq_sub : cand τ = prev τ :=
        optEnvelope_eq_of_isOptSided_subtree hM_sm hM_sided
          (fun ρ hρ ↦ kasterStageRat_eq_zero_of_lt e_d e_p s (Nat.lt_of_succ_lt hρ))
          (fun ρ hρ ↦ by
            have hne : ρ ≠ τ₀ := fun heq ↦ by rw [heq] at hρ; exact Nat.lt_irrefl _ hρ
            simp only [hne, ↓reduceIte]
            exact max_eq_left (kasterStageRat_nonneg e_d e_p s ρ))
          hτ_gt
      rw [heq_sub]
      exact kasterStageRat_le_superEnvelope e_d e_p s τ
  have hnil_cand : cand [] ≤ 1 :=
    (hacc_words [] (mem_wordsUpTo_iff.mpr (Nat.zero_le _))).trans
      (superEnvelope_trimmedBetList_nil_le_one e_d s)
  have hnext : kasterStageRat e_d e_p (s + 1) τ₀ = cand τ₀ := by
    rw [kasterStageRat_succ]
    dsimp only
    rw [hpair]
    dsimp only
    split_ifs with hc
    · rfl
    · exfalso
      refine hc ⟨by omega, hnil_cand, ?_⟩
      rw [List.all_eq_true]
      intro τ hτ
      simpa only [decide_eq_true_eq] using hacc_words τ hτ
  have hq₀_le : q₀ ≤ cand τ₀ := by
    refine (le_max_right (prev τ₀) q₀).trans ?_
    have hle := le_optEnvelope (p := p')
      (t := fun ρ ↦ max (prev ρ) (if ρ = τ₀ then q₀ else 0)) (N := s + 1)
      (fun ρ hρ ↦ by
        have hprev0 : prev ρ = 0 := kasterStageRat_eq_zero_of_lt e_d e_p s (Nat.lt_of_succ_lt hρ)
        have hne : ρ ≠ τ₀ := fun heq ↦ by rw [heq] at hρ; omega
        simp [hprev0, hne]) τ₀
    simpa only [↓reduceIte] using hle
  have hcontra : (q₀ : ℝ) ≤ K τ₀ :=
    (Rat.cast_le.mpr (hnext ▸ hq₀_le)).trans (le_enumCEKastergale e_d e_p (s + 1) τ₀)
  exact hq₀_gt.not_ge hcontra

end Papers.arxiv_2112_14416
