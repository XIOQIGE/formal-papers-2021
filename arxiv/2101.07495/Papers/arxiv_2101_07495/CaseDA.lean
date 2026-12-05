module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Grosshans, Pierre Mckenzie, Luc
   Segoufin, "Tameness and the power of programs over monoids in DA", arXiv:2101.07495,
   https://arxiv.org/abs/2101.07495, DOI: https://doi.org/10.46298/lmcs-18(3:14)2022. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07495.LocalDelayWreath
public import Papers.arxiv_2101_07495.LocallyDAPathLanguage
public import Papers.arxiv_2101_07495.SpVarietyDA
public import Papers.arxiv_2101_07495.Tameness

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.WithOne.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Locality of `DA` and Theorem 4.1 (`arXiv:2101.07495`, Section 4)

Under standard Lean axioms, this module proves Almeida's locality theorem for `DA` from first
principles via the derived category of a locally-`DA` semigroup and deduces the main
characterization theorem of Section 4 (`Theorem 4.1`):

* `isLocal_da`: `IsLocal MonoidVariety.da` (Almeida, 1996: `L(DA * D) = L(LDA)` over every finite
  non-empty alphabet).
* **Theorem 4.1 (`\label{thm:Regular_languages_programs_over_DA}`, `thm_da`, Section 4, p. 13)**:
  for every finite non-empty alphabet `α`,
  `ProgVariety α MonoidVariety.da ∩ {L | L.IsRegular} = QuasiLang α MonoidVariety.da`
  (`P(DA) ∩ Reg = L(QDA)`).
* `thm_da_nonvacuous_witness`: non-degenerate witness `{w : List Bool | w.length % 2 = 0}` over
  `Bool` belonging to `ProgVariety Bool MonoidVariety.da ∩ {L | L.IsRegular}` and
  `QuasiLang Bool MonoidVariety.da`, while strictly outside `VarietyLang Bool MonoidVariety.da`.
-/

public section

namespace Papers.arxiv_2101_07495

open PaperLib PaperLib.Monoid Cslib

/-! ### 1. Derived Category of a Locally-`DA` Semigroup and `isLocal_da` -/

private lemma isAperiodic_semigroup_of_locally_da {S : Type*} [Semigroup S] [Finite S]
    (hLoc : MonoidVariety.da.IsLocally S) (s : S) :
    ∀ {n : ℕ}, Semigroup.idempotentPower S ≤ n + 1 →
      Semigroup.powSucc s n = Semigroup.powSucc s (Semigroup.idempotentPower S - 1) := by
  let ω_S := Semigroup.idempotentPower S
  have hω_pos : 0 < ω_S := Semigroup.idempotentPower_pos S
  let f := Semigroup.powSucc s (ω_S - 1)
  have hf : IsIdempotentElem f := Semigroup.isIdempotentElem_powSucc_idempotentPower S s
  let E := Semigroup.Corner f hf
  have hDA_E : IsDA E := (MonoidVariety.contains_da_iff E).mp (hLoc f hf)
  have hcomm_f : ∀ m : ℕ, Semigroup.powSucc s m * f = f * Semigroup.powSucc s m := fun m ↦ by
    dsimp [f]
    rw [← Semigroup.powSucc_add, ← Semigroup.powSucc_add,
      show m + (ω_S - 1) + 1 = (ω_S - 1) + m + 1 by omega]
  let c : E :=
    ⟨f * s,
      by rw [← mul_assoc, hf.eq],
      by rw [mul_assoc, ← Semigroup.powSucc_zero s, hcomm_f 0, ← mul_assoc, hf.eq]⟩
  have hc_pow : ∀ m : ℕ, (c ^ (m + 1)).val = f * Semigroup.powSucc s m := by
    intro m; induction m with
    | zero => rw [pow_one]; rfl
    | succ m ih =>
      rw [pow_succ, Semigroup.Corner.val_mul, ih]
      dsimp [c]
      calc
        (f * Semigroup.powSucc s m) * (f * s) = f * (Semigroup.powSucc s m * f) * s := by
          simp [mul_assoc]
        _ = (f * f) * Semigroup.powSucc s m * s := by rw [hcomm_f m, ← mul_assoc]
        _ = f * Semigroup.powSucc s (m + 1) := by rw [hf.eq, mul_assoc, ← Semigroup.powSucc_succ]
  have hc_order : c ^ ω_S = 1 := by
    apply Semigroup.Corner.ext
    have h1 := hc_pow (ω_S - 1)
    rw [Nat.sub_add_cancel hω_pos] at h1
    rw [h1]
    exact hf.eq
  let ω_E := Semigroup.idempotentPower E
  have haper_c : c ^ ω_E = c ^ (ω_E + 1) := hDA_E.isAperiodic c
  have hc_eq_one : c = 1 := by
    have h1 : c ^ (ω_S * ω_E) = 1 := by rw [pow_mul, hc_order, one_pow]
    have h2 : c ^ ((ω_S - 1) * ω_E) * c ^ ω_E = c ^ (ω_S * ω_E) := by
      conv_rhs => rw [← Nat.sub_add_cancel hω_pos, Nat.add_mul, Nat.one_mul, pow_add]
    have h3 := congrArg (fun z : E ↦ c ^ ((ω_S - 1) * ω_E) * z) haper_c
    rw [h2, h1, pow_succ, ← mul_assoc, h2, h1, one_mul] at h3
    exact h3.symm
  have hfs_eq : Semigroup.powSucc s ω_S = f := by
    have hval : f * s = f := congrArg Semigroup.Corner.val hc_eq_one
    have hsucc : Semigroup.powSucc s ω_S = f * s := by
      dsimp [f]
      conv_lhs => rw [← Nat.sub_add_cancel hω_pos, Semigroup.powSucc_succ]
    exact hsucc.trans hval
  have hstep : ∀ d : ℕ, Semigroup.powSucc s (ω_S - 1 + d) = f := by
    intro d; induction d with
    | zero => simp [f]
    | succ d ih =>
      rw [show ω_S - 1 + (d + 1) = (ω_S - 1 + d) + 1 by omega, Semigroup.powSucc_succ, ih]
      have hsucc : f * s = Semigroup.powSucc s ω_S := by
        dsimp [f]; conv_rhs => rw [← Nat.sub_add_cancel hω_pos, Semigroup.powSucc_succ]
      rw [hsucc, hfs_eq]
  intro n hn
  have hsub : n = ω_S - 1 + (n - (ω_S - 1)) := by omega
  rw [hsub]
  exact hstep _

private lemma withOne_coe_powSucc {S : Type*} [Semigroup S] (s : S) :
    ∀ n : ℕ, ((Semigroup.powSucc s n : S) : WithOne S) = (s : WithOne S) ^ (n + 1)
  | 0 => (pow_one _).symm
  | n + 1 => by
    rw [Semigroup.powSucc_succ, WithOne.coe_mul, withOne_coe_powSucc s n, ← pow_succ]

private def mkBlock {α : Type*} (k : ℕ) (u : List α) (hu : u.length = k) : BlockAlphabet α k :=
  ⟨u, hu⟩

private lemma evalValidPath_heq_endpoints (C : FinCat) {Γ : Type} (edge : Γ → C.Mor)
    {q₀ q₁ r₀ r₁ : C.Ob} (hq₀ : q₀ = r₀) (hq₁ : q₁ = r₁) {W : List Γ}
    (hv₁ : IsValidPath C edge q₀ q₁ W) (hv₂ : IsValidPath C edge r₀ r₁ W) :
    evalValidPath C edge hv₁ = evalValidPath C edge hv₂ := by
  cases hq₀; cases hq₁; rfl

private lemma drop_ne_nil_of_add_one_le {α : Type*} {k : ℕ} {w : List α}
    (h : k + 1 ≤ w.length) : w.drop k ≠ [] := by
  intro hnil
  have := congrArg List.length hnil
  rw [List.length_drop, List.length_nil] at this
  omega

private structure FirstLeftMon (X : Type*) where
  val : Option X

private instance instFiniteFirstLeftMon (X : Type*) [Finite X] : Finite (FirstLeftMon X) :=
  Finite.of_injective FirstLeftMon.val fun ⟨_⟩ ⟨_⟩ h ↦ congrArg FirstLeftMon.mk h

private instance instMonoidFirstLeftMon (X : Type*) : Monoid (FirstLeftMon X) where
  one := ⟨none⟩
  mul a b := match a.val with | none => b | some x => ⟨some x⟩
  one_mul _ := rfl
  mul_one a := by cases a with | mk o => cases o <;> rfl
  mul_assoc a _ _ := by cases a with | mk oa => cases oa <;> rfl

private lemma isDA_firstLeftMon (X : Type*) [Finite X] : IsDA (FirstLeftMon X) := by
  intro a b
  have hidem : ∀ z : FirstLeftMon X, IsIdempotentElem z := fun ⟨oz⟩ ↦ by cases oz <;> rfl
  have hω : 0 < Semigroup.idempotentPower (FirstLeftMon X) := Semigroup.idempotentPower_pos _
  rw [pow_eq_self_of_isIdempotentElem (hidem (a * b)) hω]
  rcases a with ⟨oa⟩
  cases oa
  · change b = (1 * b) * 1 * b
    rw [one_mul, mul_one, (hidem b).eq]
  · rfl

private def derivedCat {α S : Type} [Finite α] [Semigroup S] [Finite S]
    (φ : α → S) (k : ℕ) : FinCat :=
  let Ob := BlockAlphabet α k
  let Valid (t : Ob × S × Ob) : Prop :=
    ∃ (u : List α) (hu : u ≠ []),
      lastLetters k (t.1.1 ++ u) = ⟨t.2.2.1, le_of_eq t.2.2.2⟩ ∧ semEval φ u hu = t.2.1
  let hlast_trans : ∀ {p q r : Ob} {u₁ u₂ : List α},
      lastLetters k (p.1 ++ u₁) = ⟨q.1, le_of_eq q.2⟩ →
      lastLetters k (q.1 ++ u₂) = ⟨r.1, le_of_eq r.2⟩ →
      lastLetters k (p.1 ++ (u₁ ++ u₂)) = ⟨r.1, le_of_eq r.2⟩ := by
    intro p q r u₁ u₂ h1 h2
    rw [← List.append_assoc, ← h2]
    apply Subtype.ext
    dsimp only [val_lastLetters]
    have hp_len : p.1.length = k := p.2
    have hq_len : q.1.length = k := q.2
    have hq_eq : (p.1 ++ u₁).drop ((p.1 ++ u₁).length - k) = q.1 := congrArg Subtype.val h1
    rw [← hq_eq]
    have ha : ((p.1 ++ u₁).drop ((p.1 ++ u₁).length - k) ++ u₂).length - k = u₂.length := by
      rw [hq_eq, List.length_append, hq_len, Nat.add_sub_cancel_left]
    have hb : (p.1 ++ u₁ ++ u₂).length - k = ((p.1 ++ u₁).length - k) + u₂.length := by
      rw [List.length_append, List.length_append, hp_len]; omega
    rw [ha, hb, drop_add_eq, List.drop_append_of_le_length (Nat.sub_le _ _)]
  { Ob := Ob
    instFinOb := inferInstance
    Mor := Ob ⊕ {t : Ob × S × Ob // Valid t}
    instFinMor := by
      have : Finite (Ob × S × Ob) := inferInstance
      have : Finite {t : Ob × S × Ob // Valid t} := Subtype.finite
      infer_instance
    src := fun | .inl p => p | .inr t => t.1.1
    dst := fun | .inl p => p | .inr t => t.1.2.2
    idMor := Sum.inl
    id_src := fun _ ↦ rfl
    id_dst := fun _ ↦ rfl
    comp := fun f g h ↦ match f, g with
      | .inl _, g => g
      | f, .inl _ => f
      | .inr ⟨(p, s₁, q), hv₁⟩, .inr ⟨(q', s₂, r), hv₂⟩ =>
        .inr ⟨(p, s₁ * s₂, r), by
          rcases hv₁ with ⟨u₁, hu₁, hl₁, hs₁⟩
          rcases hv₂ with ⟨u₂, hu₂, hl₂, hs₂⟩
          exact ⟨u₁ ++ u₂, List.append_ne_nil_of_left_ne_nil hu₁ u₂,
            hlast_trans hl₁ ((show q = q' from h) ▸ hl₂),
            by rw [semEval_append φ hu₁ hu₂, hs₁, hs₂]⟩⟩
    comp_src := fun f g h ↦ by
      cases f <;> cases g
      · exact h.symm
      · exact h.symm
      · rfl
      · rfl
    comp_dst := fun f g h ↦ by
      cases f <;> cases g
      · rfl
      · rfl
      · exact h
      · rfl
    id_comp := fun _ g _ ↦ by cases g <;> rfl
    comp_id := fun f _ h ↦ by
      cases f
      · exact congrArg Sum.inl h.symm
      · rfl
    comp_assoc := fun f g m _ _ ↦ by
      rcases f with _ | ⟨⟨_, _, _⟩, _⟩ <;>
      rcases g with _ | ⟨⟨_, _, _⟩, _⟩ <;>
      rcases m with _ | ⟨⟨_, _, _⟩, _⟩
      all_goals
        first | rfl | (simp only [Sum.inr.injEq]; apply Subtype.ext; dsimp; rw [mul_assoc]) }

private lemma isDA_endMon_derivedCat {α S : Type} [Finite α] [Semigroup S] [Fintype S]
    (hLoc : MonoidVariety.da.IsLocally S) (φ : α → S)
    (p : (derivedCat φ (Fintype.card S + 1)).Ob) :
    IsDA (endMon (derivedCat φ (Fintype.card S + 1)) p) := by
  classical
  let k := Fintype.card S + 1
  let C := derivedCat φ k
  let _ : Finite (endMon C p) := instFiniteEndMon C p
  have hk_gt : Fintype.card S < Fintype.card (Fin k) := by simp [k]
  have hpref_ne : ∀ i : Fin k, p.1.take (i.val + 1) ≠ [] := fun i hnil ↦ by
    have := congrArg List.length hnil
    rw [List.length_take, p.2, List.length_nil] at this
    have := i.isLt; omega
  obtain ⟨i_a, i_b, hne_i, heq_pref⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin k ↦ semEval φ (p.1.take (i.val + 1)) (hpref_ne i)) hk_gt
  obtain ⟨i₁, i₂, hlt_12, hi₂_lt, hsem_12⟩ :
      ∃ (i₁ i₂ : ℕ) (hlt : i₁ < i₂) (hi₂ : i₂ < k),
        semEval φ (p.1.take (i₁ + 1)) (hpref_ne ⟨i₁, lt_trans hlt hi₂⟩) =
        semEval φ (p.1.take (i₂ + 1)) (hpref_ne ⟨i₂, hi₂⟩) := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_i) with hlt | hgt
    · exact ⟨i_a.val, i_b.val, hlt, i_b.isLt, heq_pref⟩
    · exact ⟨i_b.val, i_a.val, hgt, i_a.isLt, heq_pref.symm⟩
  let p₁ := p.1.take (i₁ + 1)
  let p₂ := (p.1.take (i₂ + 1)).drop (i₁ + 1)
  let p₃ := p.1.drop (i₂ + 1)
  have hp₁_ne : p₁ ≠ [] := hpref_ne ⟨i₁, lt_trans hlt_12 hi₂_lt⟩
  have hp₂_ne : p₂ ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    rw [List.length_drop, List.length_take, p.2, List.length_nil] at this
    omega
  have hp₁₂_eq : p₁ ++ p₂ = p.1.take (i₂ + 1) := by
    dsimp [p₁, p₂]
    have h := List.take_append_drop (i₁ + 1) (p.1.take (i₂ + 1))
    rw [List.take_take, Nat.min_eq_left (by omega)] at h
    exact h
  have hp_decomp : p.1 = p₁ ++ p₂ ++ p₃ := by
    rw [hp₁₂_eq]; exact (List.take_append_drop (i₂ + 1) p.1).symm
  let s₁ := semEval φ p₁ hp₁_ne
  let s₂ := semEval φ p₂ hp₂_ne
  have hs₁₂ : s₁ * s₂ = s₁ := by
    have h1 := semEval_append φ hp₁_ne hp₂_ne
    have h2 : semEval φ (p₁ ++ p₂) (List.append_ne_nil_of_left_ne_nil hp₁_ne p₂) =
        semEval φ (p.1.take (i₂ + 1)) (hpref_ne ⟨i₂, hi₂_lt⟩) := by
      congr 1
    rw [← h1, h2, ← hsem_12]
  let ω_S := Semigroup.idempotentPower S
  have hωS_pos : 0 < ω_S := Semigroup.idempotentPower_pos S
  let e := Semigroup.powSucc s₂ (ω_S - 1)
  have he : IsIdempotentElem e := Semigroup.isIdempotentElem_powSucc_idempotentPower S s₂
  have hs₁_e : s₁ * e = s₁ := by
    have hall : ∀ m : ℕ, s₁ * Semigroup.powSucc s₂ m = s₁ := by
      intro m; induction m with
      | zero => exact hs₁₂
      | succ m ih => rw [Semigroup.powSucc_succ, ← mul_assoc, ih, hs₁₂]
    exact hall (ω_S - 1)
  let E := Semigroup.Corner e he
  let _ : Finite E := inferInstance
  have hDA_E : IsDA E := (MonoidVariety.contains_da_iff E).mp (hLoc e he)
  let b_opt : Option S := if hp₃ : p₃ = [] then none else some (semEval φ p₃ hp₃)
  let postMul : S → S := fun x ↦ match b_opt with | none => x | some s₃ => x * s₃
  let postMul_left : S → S := fun y ↦ match b_opt with | none => y | some s₃ => s₃ * y
  have hpost_mul : ∀ x y : S, postMul x * y = x * postMul_left y := fun x y ↦ by
    dsimp [postMul, postMul_left]; cases b_opt <;> simp [mul_assoc]
  have hpost_assoc : ∀ x y : S, postMul (x * y) = x * postMul y := fun x y ↦ by
    dsimp [postMul]; cases b_opt <;> simp [mul_assoc]
  let r := k + 1
  have hfactor_end : ∀ (sw : S) (uw : List α) (huw : uw ≠ []),
      lastLetters k (p.1 ++ uw) = ⟨p.1, le_of_eq p.2⟩ →
      semEval φ uw huw = sw →
      ∃ q_w : S, q_w * e = q_w ∧ Semigroup.powSucc sw (r - 1) = postMul q_w := by
    intro sw uw huw hlast_w hsw
    let U_r := (List.replicate r uw).flatten
    have hUr_len : k + 1 ≤ U_r.length := by
      have h1 : ∀ m : ℕ, m ≤ (List.replicate m uw).flatten.length := by
        intro m; induction m with
        | zero => exact Nat.zero_le 0
        | succ m ihm =>
          rw [List.replicate_succ, List.flatten_cons, List.length_append]
          have := List.length_pos_iff.mpr huw; omega
      exact h1 r
    have hrep_ne : ∀ d : ℕ, (List.replicate (d + 1) uw).flatten ≠ [] := fun d ↦ by
      rw [List.replicate_succ, List.flatten_cons]
      exact List.append_ne_nil_of_left_ne_nil huw _
    have hUr_iter : ∀ d : ℕ,
        lastLetters k (p.1 ++ (List.replicate (d + 1) uw).flatten) = ⟨p.1, le_of_eq p.2⟩ ∧
        semEval φ ((List.replicate (d + 1) uw).flatten) (hrep_ne d) =
          Semigroup.powSucc sw d := by
      intro d; induction d with
      | zero =>
        have hfl : (List.replicate 1 uw).flatten = uw := List.append_nil uw
        refine ⟨by rw [hfl]; exact hlast_w, ?_⟩
        have hsub : ∀ (L₀ : List α) (hL₀ : L₀ = uw) (hne₀ : L₀ ≠ []),
            semEval φ L₀ hne₀ = semEval φ uw huw := by
          rintro _ rfl _; rfl
        exact (hsub _ hfl _).trans hsw
      | succ d ihd =>
        have hrep_eq : (List.replicate (d + 1 + 1) uw).flatten =
            (List.replicate (d + 1) uw).flatten ++ uw := by
          rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
        refine ⟨?_, ?_⟩
        · rw [hrep_eq, ← List.append_assoc, ← hlast_w]
          apply Subtype.ext
          dsimp only [val_lastLetters]
          have hprev_drop :
              (p.1 ++ (List.replicate (d + 1) uw).flatten).drop
                ((p.1 ++ (List.replicate (d + 1) uw).flatten).length - k) = p.1 :=
            congrArg Subtype.val ihd.1
          conv_rhs => rw [← hprev_drop]
          have ha : ((p.1 ++ (List.replicate (d + 1) uw).flatten).drop
              ((p.1 ++ (List.replicate (d + 1) uw).flatten).length - k) ++ uw).length - k =
              uw.length := by
            rw [hprev_drop, List.length_append, p.2, Nat.add_sub_cancel_left]
          have hb : (p.1 ++ (List.replicate (d + 1) uw).flatten ++ uw).length - k =
              ((p.1 ++ (List.replicate (d + 1) uw).flatten).length - k) + uw.length := by
            rw [List.length_append, List.length_append, p.2]; omega
          rw [ha, hb, drop_add_eq, List.drop_append_of_le_length (Nat.sub_le _ _)]
        · have hsub : ∀ (L₀ : List α) (hL₀ : L₀ = (List.replicate (d + 1) uw).flatten ++ uw)
              (hne₀ : L₀ ≠ []),
              semEval φ L₀ hne₀ = semEval φ ((List.replicate (d + 1) uw).flatten) (hrep_ne d) *
                semEval φ uw huw := by
            rintro _ rfl _; exact semEval_append φ (hrep_ne d) huw
          rw [hsub _ hrep_eq _, ihd.2, hsw, Semigroup.powSucc_succ]
    obtain ⟨hl_k, hs_k⟩ := hUr_iter k
    have hdrop_Ur : U_r.drop (U_r.length - k) = p.1 := by
      have h1 := congrArg Subtype.val hl_k
      dsimp only [val_lastLetters, U_r, r] at h1 ⊢
      have ha : (p.1 ++ U_r).length - k = p.1.length + (U_r.length - k) := by
        rw [List.length_append, p.2]; omega
      rw [ha, drop_add_eq, List.drop_left] at h1
      exact h1
    let U_pref := U_r.take (U_r.length - k)
    have hUpref_ne : U_pref ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      rw [List.length_take, List.length_nil] at this
      omega
    have hUr_split : U_r = U_pref ++ p.1 := by
      rw [← hdrop_Ur]; exact (List.take_append_drop (U_r.length - k) U_r).symm
    let q_w := semEval φ U_pref hUpref_ne * s₁
    refine ⟨q_w, by dsimp [q_w]; rw [mul_assoc, hs₁_e], ?_⟩
    rw [show r - 1 = k from rfl, ← hs_k]
    have hp_ne : p.1 ≠ [] := List.length_pos_iff.mp (by rw [p.2]; omega)
    have hsub1 : ∀ (L₀ : List α) (hL₀ : L₀ = U_pref ++ p.1) (hne₀ : L₀ ≠ []),
        semEval φ L₀ hne₀ = semEval φ U_pref hUpref_ne * semEval φ p.1 hp_ne := by
      rintro _ rfl _; exact semEval_append φ hUpref_ne hp_ne
    rw [hsub1 _ hUr_split _]
    by_cases hp₃_nil : p₃ = []
    · have hp_eq12 : p.1 = p₁ ++ p₂ := by simpa [hp₃_nil] using hp_decomp
      have hsub2 : ∀ (L₀ : List α) (hL₀ : L₀ = p₁ ++ p₂) (hne₀ : L₀ ≠ []),
          semEval φ L₀ hne₀ = s₁ * s₂ := by
        rintro _ rfl _; exact semEval_append φ hp₁_ne hp₂_ne
      rw [hsub2 _ hp_eq12 _, hs₁₂]
      dsimp [postMul, b_opt, q_w]
      simp [hp₃_nil]
    · have hp₁₂_ne : p₁ ++ p₂ ≠ [] := List.append_ne_nil_of_left_ne_nil hp₁_ne p₂
      have hsub2 : ∀ (L₀ : List α) (hL₀ : L₀ = (p₁ ++ p₂) ++ p₃) (hne₀ : L₀ ≠ []),
          semEval φ L₀ hne₀ = (s₁ * s₂) * semEval φ p₃ hp₃_nil := by
        rintro _ rfl _
        rw [semEval_append φ hp₁₂_ne hp₃_nil, semEval_append φ hp₁_ne hp₂_ne]
      rw [hsub2 _ hp_decomp _, hs₁₂]
      dsimp [postMul, b_opt, q_w]
      simp [hp₃_nil, mul_assoc]
  -- Helper connecting powers in `endMon C p` for `.inr` elements to `Semigroup.powSucc` in `S`
  have hpow_inr : ∀ (z : endMon C p) (sz : S) (hz_v : _)
      (hz : z.1 = Sum.inr ⟨(p, sz, p), hz_v⟩) (m : ℕ),
      ∃ hz_m, (z ^ (m + 1)).1 = Sum.inr ⟨(p, Semigroup.powSucc sz m, p), hz_m⟩ := by
    intro z sz hz_v hz m
    induction m with
    | zero => exact ⟨hz_v, by rw [pow_one]; exact hz⟩
    | succ m ihm =>
      obtain ⟨hz_m, hm_eq⟩ := ihm
      rw [pow_succ]
      have hcomp : ∀ (A B : C.Mor) (hA : A = Sum.inr ⟨(p, Semigroup.powSucc sz m, p), hz_m⟩)
          (hB : B = Sum.inr ⟨(p, sz, p), hz_v⟩) (hc : C.dst A = C.src B),
          ∃ hz_next, C.comp A B hc = Sum.inr ⟨(p, Semigroup.powSucc sz (m + 1), p), hz_next⟩ := by
        rintro _ _ rfl rfl _
        exact ⟨_, rfl⟩
      exact hcomp _ _ hm_eq hz _
  let ω := Semigroup.idempotentPower (endMon C p)
  have hω_pos : 0 < ω := Semigroup.idempotentPower_pos _
  intro x y
  rcases hx_case : x.1 with p_x | ⟨⟨px₁, sx, px₂⟩, hx_v⟩
  · have hpx : p_x = p := by
      have h := x.2.1
      rw [hx_case] at h
      exact h
    subst p_x
    have hx1 : x = 1 := Subtype.ext hx_case
    rw [hx1, one_mul, mul_one]
    exact (isIdempotentElem_pow_idempotentPower y).symm
  · have hpx₁ : px₁ = p := by
      have h := x.2.1
      rw [hx_case] at h
      exact h
    have hpx₂ : px₂ = p := by
      have h := x.2.2
      rw [hx_case] at h
      exact h
    subst px₁; subst px₂
    rcases hy_case : y.1 with p_y | ⟨⟨py₁, sy, py₂⟩, hy_v⟩
    · have hpy : p_y = p := by
        have h := y.2.1
        rw [hy_case] at h
        exact h
      subst p_y
      have hy1 : y = 1 := Subtype.ext hy_case
      rw [hy1, mul_one]
      obtain ⟨hx_ω, hpow_ω⟩ := hpow_inr x sx hx_v hx_case (ω - 1)
      rw [Nat.sub_add_cancel hω_pos] at hpow_ω
      have hidem_xω : IsIdempotentElem (x ^ ω) := isIdempotentElem_pow_idempotentPower x
      have hidem_sx : IsIdempotentElem (Semigroup.powSucc sx (ω - 1)) := by
        have h1 := congrArg Subtype.val hidem_xω
        change C.comp (x ^ ω).1 (x ^ ω).1 _ = (x ^ ω).1 at h1
        have h2 : ∀ (A : C.Mor) (hA : A = Sum.inr ⟨(p, Semigroup.powSucc sx (ω - 1), p), hx_ω⟩)
            (hc : C.dst A = C.src A),
            C.comp A A hc = A →
            Semigroup.powSucc sx (ω - 1) * Semigroup.powSucc sx (ω - 1) =
              Semigroup.powSucc sx (ω - 1) := by
          rintro _ rfl _ hEq
          exact congrArg (fun t : _ × S × _ ↦ t.2.1) (congrArg Subtype.val (Sum.inr.inj hEq))
        exact h2 _ hpow_ω _ h1
      have hsx_eq_ωS : Semigroup.powSucc sx (ω - 1) = Semigroup.powSucc sx (ω_S - 1) :=
        Semigroup.powSucc_eq_powSucc_idempotentPower hω_pos sx hidem_sx
      obtain ⟨hx_rhs, hpow_rhs⟩ := hpow_inr x sx hx_v hx_case (2 * ω)
      have hrhs_pow : x ^ ω * x * x ^ ω = x ^ (2 * ω + 1) := by
        rw [← pow_succ, ← pow_add, show ω + 1 + ω = 2 * ω + 1 by omega]
      rw [hrhs_pow]
      apply Subtype.ext
      rw [hpow_ω, hpow_rhs]
      congr 1
      apply Subtype.ext
      dsimp
      rw [hsx_eq_ωS]
      have haper2 : Semigroup.powSucc sx (2 * ω) = Semigroup.powSucc sx (ω_S - 1) := by
        have h1 : Semigroup.powSucc sx (ω - 1 + 1) = Semigroup.powSucc sx (ω_S - 1) := by
          rw [Semigroup.powSucc_succ, hsx_eq_ωS]
          have h2 := isAperiodic_semigroup_of_locally_da hLoc sx (n := ω_S) (by omega)
          rwa [show ω_S = (ω_S - 1) + 1 by omega, Semigroup.powSucc_succ] at h2
        have hiter : ∀ d : ℕ, Semigroup.powSucc sx (ω - 1 + d) =
            Semigroup.powSucc sx (ω_S - 1) := by
          intro d; induction d with
          | zero => exact hsx_eq_ωS
          | succ d ihd =>
            rw [show ω - 1 + (d + 1) = (ω - 1 + d) + 1 by omega, Semigroup.powSucc_succ, ihd,
              ← hsx_eq_ωS, ← Semigroup.powSucc_succ, h1, hsx_eq_ωS]
        rw [show 2 * ω = ω - 1 + (ω + 1) by omega]
        exact hiter (ω + 1)
      rw [haper2]
    · -- Both `x` and `y` are `.inr` endomorphisms of `p`
      have hpy₁ : py₁ = p := by
        have h := y.2.1
        rw [hy_case] at h
        exact h
      have hpy₂ : py₂ = p := by
        have h := y.2.2
        rw [hy_case] at h
        exact h
      subst py₁; subst py₂
      have hxy_case : ∃ hxy_v, (x * y).1 = Sum.inr ⟨(p, sx * sy, p), hxy_v⟩ := by
        have hcomp : ∀ (A B : C.Mor) (hA : A = Sum.inr ⟨(p, sx, p), hx_v⟩)
            (hB : B = Sum.inr ⟨(p, sy, p), hy_v⟩) (hc : C.dst A = C.src B),
            ∃ hv, C.comp A B hc = Sum.inr ⟨(p, sx * sy, p), hv⟩ := by
          rintro _ _ rfl rfl _; exact ⟨_, rfl⟩
        exact hcomp _ _ hx_case hy_case _
      have hyx_case : ∃ hyx_v, (y * x).1 = Sum.inr ⟨(p, sy * sx, p), hyx_v⟩ := by
        have hcomp : ∀ (A B : C.Mor) (hA : A = Sum.inr ⟨(p, sy, p), hy_v⟩)
            (hB : B = Sum.inr ⟨(p, sx, p), hx_v⟩) (hc : C.dst A = C.src B),
            ∃ hv, C.comp A B hc = Sum.inr ⟨(p, sy * sx, p), hv⟩ := by
          rintro _ _ rfl rfl _; exact ⟨_, rfl⟩
        exact hcomp _ _ hy_case hx_case _
      obtain ⟨hxy_v, hxy_eq⟩ := hxy_case
      obtain ⟨hyx_v, hyx_eq⟩ := hyx_case
      rcases hxy_v with ⟨uxy, huxy, hl_xy, hs_xy⟩
      rcases hyx_v with ⟨uyx, huyx, hl_yx, hs_yx⟩
      obtain ⟨q_xy, hq_xy_e, hpow_xy_r⟩ := hfactor_end (sx * sy) uxy huxy hl_xy hs_xy
      obtain ⟨q_yx, hq_yx_e, hpow_yx_r⟩ := hfactor_end (sy * sx) uyx huyx hl_yx hs_yx
      let γ_E : E :=
        ⟨e * postMul_left (sx * q_yx),
          by rw [← mul_assoc, he.eq],
          by
            dsimp [postMul_left]
            cases b_opt <;> simp [mul_assoc, hq_yx_e]⟩
      let δ_E : E :=
        ⟨e * postMul_left (sy * q_xy),
          by rw [← mul_assoc, he.eq],
          by
            dsimp [postMul_left]
            cases b_opt <;> simp [mul_assoc, hq_xy_e]⟩
      -- Compute transitions in `WithOne S`
      let sxW : WithOne S := sx
      let syW : WithOne S := sy
      let qxyW : WithOne S := q_xy
      let qyxW : WithOne S := q_yx
      have hr_pos : 1 ≤ r := by dsimp [r]; omega
      have hpost_xyW : ((postMul q_xy : S) : WithOne S) = (sxW * syW) ^ r := by
        rw [← hpow_xy_r, withOne_coe_powSucc, Nat.sub_add_cancel hr_pos, WithOne.coe_mul]
      have hpost_yxW : ((postMul q_yx : S) : WithOne S) = (syW * sxW) ^ r := by
        rw [← hpow_yx_r, withOne_coe_powSucc, Nat.sub_add_cancel hr_pos, WithOne.coe_mul]
      have hshift_yx : sxW * (syW * sxW) ^ r = (sxW * syW) ^ r * sxW := by
        have hall : ∀ m : ℕ, sxW * (syW * sxW) ^ m = (sxW * syW) ^ m * sxW := by
          intro m; induction m with
          | zero => simp
          | succ m ihm =>
            calc
              sxW * (syW * sxW) ^ (m + 1) = (sxW * syW) * (sxW * (syW * sxW) ^ m) := by
                rw [pow_succ']; simp [mul_assoc]
              _ = (sxW * syW) ^ (m + 1) * sxW := by rw [ihm, ← mul_assoc, ← pow_succ']
        exact hall r
      have hstep_xy_γ : qxyW * (γ_E.val : WithOne S) = (sxW * syW) ^ r * sxW * qyxW := by
        have hS : q_xy * γ_E.val = postMul q_xy * sx * q_yx := by
          dsimp [γ_E]
          rw [← mul_assoc, hq_xy_e, ← hpost_mul, ← mul_assoc]
        have hW := congrArg (WithOne.coe : S → WithOne S) hS
        simp only [WithOne.coe_mul] at hW
        rwa [hpost_xyW] at hW
      have hstep_yx_γ : qyxW * (γ_E.val : WithOne S) = (syW * sxW) ^ r * sxW * qyxW := by
        have hS : q_yx * γ_E.val = postMul q_yx * sx * q_yx := by
          dsimp [γ_E]
          rw [← mul_assoc, hq_yx_e, ← hpost_mul, ← mul_assoc]
        have hW := congrArg (WithOne.coe : S → WithOne S) hS
        simp only [WithOne.coe_mul] at hW
        rwa [hpost_yxW] at hW
      have hstep_yx_δ : qyxW * (δ_E.val : WithOne S) = (syW * sxW) ^ r * syW * qxyW := by
        have hS : q_yx * δ_E.val = postMul q_yx * sy * q_xy := by
          dsimp [δ_E]
          rw [← mul_assoc, hq_yx_e, ← hpost_mul, ← mul_assoc]
        have hW := congrArg (WithOne.coe : S → WithOne S) hS
        simp only [WithOne.coe_mul] at hW
        rwa [hpost_yxW] at hW
      have hstep_γδ : qxyW * ((γ_E * δ_E).val : WithOne S) =
          (sxW * syW) ^ (2 * r + 1) * qxyW := by
        rw [Semigroup.Corner.val_mul, WithOne.coe_mul, ← mul_assoc, hstep_xy_γ,
          mul_assoc _ qyxW, hstep_yx_δ]
        calc
          ((sxW * syW) ^ r * sxW) * ((syW * sxW) ^ r * syW * qxyW) =
              (sxW * syW) ^ r * (sxW * (syW * sxW) ^ r) * syW * qxyW := by simp [mul_assoc]
          _ = (sxW * syW) ^ r * ((sxW * syW) ^ r * sxW) * syW * qxyW := by rw [hshift_yx]
          _ = ((sxW * syW) ^ r * (sxW * syW) ^ r * (sxW * syW)) * qxyW := by simp [mul_assoc]
          _ = (sxW * syW) ^ (2 * r + 1) * qxyW := by
            rw [← pow_add, ← pow_succ, show r + r + 1 = 2 * r + 1 by omega]
      have hpow_γδ : ∀ d : ℕ,
          qxyW * (((γ_E * δ_E) ^ (d + 1)).val : WithOne S) =
            (sxW * syW) ^ ((d + 1) * (2 * r + 1)) * qxyW := by
        intro d; induction d with
        | zero => rw [pow_one, Nat.one_mul]; exact hstep_γδ
        | succ d ihd =>
          have hexp_d : (d + 1) * (2 * r + 1) + (2 * r + 1) = (d + 1 + 1) * (2 * r + 1) := by
            conv_rhs => rw [Nat.add_mul, Nat.one_mul]
          rw [pow_succ, Semigroup.Corner.val_mul, WithOne.coe_mul, ← mul_assoc, ihd,
            mul_assoc _ qxyW, hstep_γδ, ← mul_assoc, ← pow_add, hexp_d]
      let ω_E := Semigroup.idempotentPower E
      have hωE_pos : 0 < ω_E := Semigroup.idempotentPower_pos E
      let m := ω_E * ω_S
      have hm_pos : 1 ≤ m := Nat.mul_pos hωE_pos hωS_pos
      have hm_ge_ωS : ω_S ≤ m := by
        dsimp [m]; exact Nat.le_mul_of_pos_left ω_S hωE_pos
      have hE_eq : (γ_E * δ_E) ^ m = (γ_E * δ_E) ^ m * γ_E * (γ_E * δ_E) ^ m := by
        have h1 : (γ_E * δ_E) ^ m = (γ_E * δ_E) ^ ω_E := by
          dsimp [m]; rw [pow_mul]
          exact pow_eq_self_of_isIdempotentElem
            (isIdempotentElem_pow_idempotentPower (γ_E * δ_E)) hωS_pos
        rw [h1]
        exact hDA_E γ_E δ_E
      have haper_xysy : ∀ {t : ℕ}, ω_S ≤ t →
          (sxW * syW) ^ t = ((Semigroup.powSucc (sx * sy) (ω_S - 1) : S) : WithOne S) := by
        intro t ht
        have hpos_t : 1 ≤ t := le_trans hωS_pos ht
        rw [← WithOne.coe_mul, ← Nat.sub_add_cancel hpos_t, ← withOne_coe_powSucc,
          isAperiodic_semigroup_of_locally_da hLoc (sx * sy) (by omega)]
      have hlhs_W : ((postMul (q_xy * ((γ_E * δ_E) ^ m).val) : S) : WithOne S) =
          ((Semigroup.powSucc (sx * sy) (ω_S - 1) : S) : WithOne S) := by
        have h1 : ((q_xy * ((γ_E * δ_E) ^ m).val : S) : WithOne S) =
            (sxW * syW) ^ (m * (2 * r + 1)) * qxyW := by
          rw [WithOne.coe_mul, ← Nat.sub_add_cancel hm_pos, hpow_γδ (m - 1),
            Nat.sub_add_cancel hm_pos]
        have h1_S : q_xy * ((γ_E * δ_E) ^ m).val =
            Semigroup.powSucc (sx * sy) (m * (2 * r + 1) - 1) * q_xy := by
          apply WithOne.coe_inj.mp
          rw [h1, WithOne.coe_mul, withOne_coe_powSucc,
            Nat.sub_add_cancel (Nat.mul_pos hm_pos (by omega)), WithOne.coe_mul]
        rw [h1_S, hpost_assoc, WithOne.coe_mul, withOne_coe_powSucc,
          Nat.sub_add_cancel (Nat.mul_pos hm_pos (by omega)), WithOne.coe_mul, hpost_xyW,
          ← pow_add]
        exact haper_xysy (le_trans hm_ge_ωS
          (le_trans (Nat.le_mul_of_pos_right m (by omega)) (Nat.le_add_right _ _)))
      have hrhs_W :
          ((postMul (q_xy * ((γ_E * δ_E) ^ m * γ_E * (γ_E * δ_E) ^ m).val) : S) : WithOne S) =
          ((Semigroup.powSucc (sx * sy) (ω_S - 1) * sx *
            Semigroup.powSucc (sx * sy) (ω_S - 1) : S) : WithOne S) := by
        have hmid_W : ((q_xy * ((γ_E * δ_E) ^ m * γ_E * (γ_E * δ_E) ^ m).val : S) : WithOne S) =
            (sxW * syW) ^ (m * (2 * r + 1) + 2 * r) * sxW *
              (sxW * syW) ^ (r + 1 + (m - 1) * (2 * r + 1)) * qxyW := by
          rw [WithOne.coe_mul, Semigroup.Corner.val_mul, Semigroup.Corner.val_mul,
            WithOne.coe_mul, WithOne.coe_mul, ← mul_assoc, ← mul_assoc]
          have hp1 : qxyW * (((γ_E * δ_E) ^ m).val : WithOne S) =
              (sxW * syW) ^ (m * (2 * r + 1)) * qxyW := by
            rw [← Nat.sub_add_cancel hm_pos, hpow_γδ (m - 1), Nat.sub_add_cancel hm_pos]
          rw [hp1, mul_assoc _ qxyW, hstep_xy_γ]
          conv_lhs => rhs; rw [← Nat.sub_add_cancel hm_pos, pow_succ', Semigroup.Corner.val_mul,
            WithOne.coe_mul, Semigroup.Corner.val_mul, WithOne.coe_mul]
          simp only [← mul_assoc]
          rw [mul_assoc _ qyxW (γ_E.val : WithOne S), hstep_yx_γ]
          simp only [← mul_assoc]
          rw [mul_assoc _ qyxW (δ_E.val : WithOne S), hstep_yx_δ]
          simp only [← mul_assoc]
          have hmerge :
              (sxW * syW) ^ (m * (2 * r + 1)) * (sxW * syW) ^ r * sxW *
                (syW * sxW) ^ r * sxW * (syW * sxW) ^ r * syW * qxyW =
              (sxW * syW) ^ (m * (2 * r + 1) + 2 * r) * sxW *
                (sxW * syW) ^ (r + 1) * qxyW := by
            calc
              _ = (sxW * syW) ^ (m * (2 * r + 1)) * (sxW * syW) ^ r *
                  (sxW * (syW * sxW) ^ r) * sxW * ((syW * sxW) ^ r * syW) * qxyW := by
                simp [mul_assoc]
              _ = (sxW * syW) ^ (m * (2 * r + 1)) * (sxW * syW) ^ r *
                  ((sxW * syW) ^ r * sxW) * (sxW * (syW * sxW) ^ r * syW) * qxyW := by
                conv_lhs => rw [hshift_yx]
                simp [mul_assoc]
              _ = ((sxW * syW) ^ (m * (2 * r + 1)) * (sxW * syW) ^ r * (sxW * syW) ^ r) *
                  sxW * ((sxW * syW) ^ r * sxW * syW) * qxyW := by
                conv_lhs => rw [hshift_yx]
                simp [mul_assoc]
              _ = (sxW * syW) ^ (m * (2 * r + 1) + 2 * r) * sxW *
                  (sxW * syW) ^ (r + 1) * qxyW := by
                rw [← pow_add, ← pow_add,
                  show m * (2 * r + 1) + r + r = m * (2 * r + 1) + 2 * r by omega,
                  mul_assoc ((sxW * syW) ^ r) sxW syW, ← pow_succ]
          rw [hmerge]
          rcases Nat.eq_zero_or_pos (m - 1) with hm1_0 | hm1_pos
          · rw [hm1_0, pow_zero, Nat.zero_mul, Nat.add_zero]
            change _ * (e : WithOne S) = _
            have hqe : qxyW * (e : WithOne S) = qxyW := by
              dsimp [qxyW]; rw [← WithOne.coe_mul, hq_xy_e]
            rw [mul_assoc, hqe]
          · rw [← Nat.sub_add_cancel hm1_pos, mul_assoc _ qxyW, hpow_γδ (m - 1 - 1),
              Nat.sub_add_cancel hm1_pos]
            simp only [← mul_assoc]
            congr 1
            rw [mul_assoc _ ((sxW * syW) ^ (r + 1)), ← pow_add]
        let LHS_mid : S :=
          Semigroup.powSucc (sx * sy) (m * (2 * r + 1) + 2 * r - 1) * sx *
            Semigroup.powSucc (sx * sy) (r + 1 + (m - 1) * (2 * r + 1) - 1)
        have hmid_S : q_xy * ((γ_E * δ_E) ^ m * γ_E * (γ_E * δ_E) ^ m).val = LHS_mid * q_xy := by
          apply WithOne.coe_inj.mp
          rw [hmid_W]
          dsimp [LHS_mid]
          simp only [WithOne.coe_mul, withOne_coe_powSucc,
            Nat.sub_add_cancel (by omega : 1 ≤ m * (2 * r + 1) + 2 * r),
            Nat.sub_add_cancel (by omega : 1 ≤ r + 1 + (m - 1) * (2 * r + 1))]
          rfl
        have hexp1 : ω_S ≤ m * (2 * r + 1) + 2 * r :=
          le_trans hm_ge_ωS (le_trans (Nat.le_mul_of_pos_right m (by omega)) (Nat.le_add_right _ _))
        have hexp2 : ω_S ≤ r + 1 + (m - 1) * (2 * r + 1) + r := by
          have h1 : m ≤ m * (2 * r + 1) := Nat.le_mul_of_pos_right m (by omega)
          have h2 : m * (2 * r + 1) = (m - 1) * (2 * r + 1) + (2 * r + 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hm_pos, Nat.add_mul, Nat.one_mul]
          have h3 : (m - 1) * (2 * r + 1) + (2 * r + 1) = r + 1 + (m - 1) * (2 * r + 1) + r := by
            generalize (m - 1) * (2 * r + 1) = P; omega
          exact le_trans hm_ge_ωS (h3 ▸ h2 ▸ h1)
        rw [hmid_S, hpost_assoc]
        dsimp only [LHS_mid]
        simp only [WithOne.coe_mul]
        conv_lhs =>
          rw [withOne_coe_powSucc, withOne_coe_powSucc, WithOne.coe_mul,
            Nat.sub_add_cancel (by omega : 1 ≤ m * (2 * r + 1) + 2 * r),
            Nat.sub_add_cancel (by omega : 1 ≤ r + 1 + (m - 1) * (2 * r + 1)),
            hpost_xyW, mul_assoc _ ((sxW * syW) ^ (r + 1 + (m - 1) * (2 * r + 1))), ← pow_add,
            haper_xysy hexp1, haper_xysy hexp2]
      have hS_da : Semigroup.powSucc (sx * sy) (ω_S - 1) =
          Semigroup.powSucc (sx * sy) (ω_S - 1) * sx *
            Semigroup.powSucc (sx * sy) (ω_S - 1) := by
        apply WithOne.coe_inj.mp
        rw [← hlhs_W, ← hrhs_W]
        exact congrArg (fun z : E ↦ ((postMul (q_xy * z.val) : S) : WithOne S)) hE_eq
      -- Connect `Semigroup.powSucc (sx * sy) (ω - 1)` to `Semigroup.powSucc (sx * sy) (ω_S - 1)`
      obtain ⟨hxy_ω, hpow_xy_ω⟩ := hpow_inr (x * y) (sx * sy) _ hxy_eq (ω - 1)
      rw [Nat.sub_add_cancel hω_pos] at hpow_xy_ω
      have hidem_xyω : IsIdempotentElem ((x * y) ^ ω) :=
        isIdempotentElem_pow_idempotentPower (x * y)
      have hidem_sxy : IsIdempotentElem (Semigroup.powSucc (sx * sy) (ω - 1)) := by
        have h1 := congrArg Subtype.val hidem_xyω
        change C.comp ((x * y) ^ ω).1 ((x * y) ^ ω).1 _ = ((x * y) ^ ω).1 at h1
        have h2 : ∀ (A : C.Mor)
            (hA : A = Sum.inr ⟨(p, Semigroup.powSucc (sx * sy) (ω - 1), p), hxy_ω⟩)
            (hc : C.dst A = C.src A),
            C.comp A A hc = A →
            Semigroup.powSucc (sx * sy) (ω - 1) * Semigroup.powSucc (sx * sy) (ω - 1) =
              Semigroup.powSucc (sx * sy) (ω - 1) := by
          rintro _ rfl _ hEq
          exact congrArg (fun t : _ × S × _ ↦ t.2.1) (congrArg Subtype.val (Sum.inr.inj hEq))
        exact h2 _ hpow_xy_ω _ h1
      have hsxy_eq : Semigroup.powSucc (sx * sy) (ω - 1) =
          Semigroup.powSucc (sx * sy) (ω_S - 1) :=
        Semigroup.powSucc_eq_powSucc_idempotentPower hω_pos (sx * sy) hidem_sxy
      apply Subtype.ext
      change ((x * y) ^ ω).1 = C.comp (C.comp ((x * y) ^ ω).1 x.1 _) ((x * y) ^ ω).1 _
      have hrhs_mor : ∀ (A B : C.Mor)
          (hA : A = Sum.inr ⟨(p, Semigroup.powSucc (sx * sy) (ω - 1), p), hxy_ω⟩)
          (hB : B = Sum.inr ⟨(p, sx, p), hx_v⟩)
          (hc1 : C.dst A = C.src B) (hc2 : C.dst (C.comp A B hc1) = C.src A),
          ∃ hv_r, C.comp (C.comp A B hc1) A hc2 =
            Sum.inr ⟨(p, Semigroup.powSucc (sx * sy) (ω - 1) * sx *
              Semigroup.powSucc (sx * sy) (ω - 1), p), hv_r⟩ := by
        rintro _ _ rfl rfl _ _
        exact ⟨_, rfl⟩
      obtain ⟨hv_r, hcomp_r⟩ := hrhs_mor _ _ hpow_xy_ω hx_case _ _
      rw [hcomp_r, hpow_xy_ω]
      congr 1
      apply Subtype.ext
      dsimp
      rw [hsxy_eq, ← hS_da]

/-- **Almeida's locality theorem for `DA` (Almeida, 1996; Section 2, p. 4 & Section 4, p. 13)**:
`MonoidVariety.da` is a local variety of finite monoids (`L(DA * D) = L(LDA)` over every finite
non-empty alphabet). -/
theorem isLocal_da : IsLocal MonoidVariety.da := by
  classical
  intro α _ _
  apply Set.Subset.antisymm (delayWreathLang_subset_localSemigroupVariety MonoidVariety.da α)
  rintro L ⟨hreg, hL_lda⟩
  have _ : Finite L.SyntacticMonoid :=
    (_root_.Language.IsRegular.iff_finite_syntacticMonoid L).mp hreg
  let S := SyntacticSemigroup L
  have _ : Finite S := inferInstance
  let _ : Fintype S := Fintype.ofFinite S
  have hLoc : MonoidVariety.da.IsLocally S :=
    (MonoidVariety.contains_localSemigroupVariety_iff MonoidVariety.da S).mp hL_lda
  obtain ⟨a₀⟩ := ‹Nonempty α›
  let φ : α → S := fun a ↦
    ⟨L.homSyntacticMonoid (FreeMonoid.of a), [a], List.cons_ne_nil a [], rfl⟩
  have hsem_syn : ∀ {w : List α} (hw : w ≠ []),
      (semEval φ w hw).1 = L.homSyntacticMonoid (FreeMonoid.ofList w) := by
    intro w; induction w with
    | nil => intro hw; exact absurd rfl hw
    | cons a rest ih =>
      intro _
      rcases rest with _ | ⟨b, rest'⟩
      · rfl
      · have ih' := ih (List.cons_ne_nil b rest')
        change L.homSyntacticMonoid (FreeMonoid.of a) * (semEval φ (b :: rest') _).1 =
          L.homSyntacticMonoid (FreeMonoid.ofList ([a] ++ (b :: rest')))
        rw [ih', FreeMonoid.ofList_append, map_mul]; rfl
  let F_syn : Set S := {s | s.1 ∈ (L.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L}
  have hmemL_iff : ∀ {w : List α} (hw : w ≠ []), w ∈ L ↔ semEval φ w hw ∈ F_syn := fun {w} hw ↦ by
    change w ∈ L ↔ (semEval φ w hw).1 ∈ (L.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L
    rw [hsem_syn hw]
    refine ⟨fun hwL ↦ ⟨w, hwL, rfl⟩, ?_⟩
    rintro ⟨y, hy, heq⟩
    have hmy := (_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp heq) [] []
    simp only [List.nil_append, List.append_nil] at hmy
    exact hmy.mp hy
  let k := Fintype.card S + 1
  have hk_pos : 1 ≤ k := Nat.le_add_left 1 _
  let C := derivedCat φ k
  have hDA_C : ∀ p : C.Ob, IsDA (endMon C p) := isDA_endMon_derivedCat hLoc φ
  let Γ := α × BoundedWord α k
  let _ : Finite Γ := inferInstance
  let defOb : BlockAlphabet α k := ⟨List.replicate k a₀, List.length_replicate⟩
  let nextBlock (p : BlockAlphabet α k) (a : α) : BlockAlphabet α k :=
    ⟨(p.1 ++ [a]).drop 1, by simp [p.2]⟩
  have hnext_valid : ∀ (p : BlockAlphabet α k) (a : α),
      lastLetters k (p.1 ++ [a]) = ⟨(nextBlock p a).1, le_of_eq (nextBlock p a).2⟩ :=
    fun p a ↦ by
      apply Subtype.ext
      dsimp [val_lastLetters, nextBlock]
      rw [List.length_append, p.2, List.length_singleton, Nat.add_sub_cancel_left]
  let edge : Γ → C.Mor := fun ⟨a, h⟩ ↦
    if heq : h.1.length = k then
      let p : BlockAlphabet α k := ⟨h.1, heq⟩
      let q := nextBlock p a
      Sum.inr ⟨(p, φ a, q), ⟨[a], List.cons_ne_nil a [], hnext_valid p a, rfl⟩⟩
    else
      C.idMor defOb
  -- Short words (`w.length ≤ k`) and length `≥ k + 1` indicator in `DelayWreathLang`
  let L_short : _root_.Language α :=
    {w | lastLetters (k + 1) w ∈ {b : BoundedWord α (k + 1) | b.1.length ≤ k ∧ b.1 ∈ L}}
  have hL_short_dw : DelayWreathLang α MonoidVariety.da L_short := .of_last_letters (k + 1) _
  have hL_short_iff : ∀ w : List α, w ∈ L_short ↔ w.length ≤ k ∧ w ∈ L := fun w ↦ by
    change (lastLetters (k + 1) w).1.length ≤ k ∧ (lastLetters (k + 1) w).1 ∈ L ↔ _
    dsimp only [val_lastLetters]
    rcases le_or_gt w.length k with hle | hgt
    · rw [show w.length - (k + 1) = 0 by omega, List.drop_zero]
    · rw [List.length_drop]
      exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  let L_ge : _root_.Language α :=
    {w | lastLetters (k + 1) w ∈ {b : BoundedWord α (k + 1) | b.1.length = k + 1}}
  have hL_ge_dw : DelayWreathLang α MonoidVariety.da L_ge := .of_last_letters (k + 1) _
  have hL_ge_iff : ∀ w : List α, w ∈ L_ge ↔ k + 1 ≤ w.length := fun w ↦ by
    change (lastLetters (k + 1) w).1.length = k + 1 ↔ k + 1 ≤ w.length
    rw [val_lastLetters, List.length_drop]; omega
  -- First `k` letters (`w.take k = p₀.1`) via `FirstLeftMon (BlockAlphabet α k) ∈ DA`
  let homFirst : FreeMonoid Γ →* FirstLeftMon (BlockAlphabet α k) :=
    FreeMonoid.lift fun xp ↦
      if h : xp.2.1.length = k then ⟨some ⟨xp.2.1, h⟩⟩ else 1
  let L_first_tag (p₀ : BlockAlphabet α k) : _root_.Language Γ :=
    (homFirst ∘ FreeMonoid.ofList) ⁻¹' ({⟨some p₀⟩} : Set (FirstLeftMon (BlockAlphabet α k)))
  have hL_first_dw : ∀ p₀ : BlockAlphabet α k,
      DelayWreathLang α MonoidVariety.da {w | tagPrev k w ∈ L_first_tag p₀} := fun p₀ ↦ by
    have hreg_f : (L_first_tag p₀).IsRegular :=
      _root_.Language.IsRegular.of_finite_monoid homFirst _
    have hDA_f : MonoidVariety.da.Contains (FirstLeftMon (BlockAlphabet α k)) :=
      (MonoidVariety.contains_da_iff _).mpr (isDA_firstLeftMon _)
    have hV_f : MonoidVariety.da.Contains (L_first_tag p₀).SyntacticMonoid :=
      MonoidVariety.da.contains_of_divides hDA_f
        (PaperLib.Language.syntacticMonoid_divides_of_recognizes homFirst _ rfl)
    exact .of_tagged k hreg_f hV_f
  have hL_first_iff : ∀ (p₀ : BlockAlphabet α k) {w : List α}, k + 1 ≤ w.length →
      (tagPrev k w ∈ L_first_tag p₀ ↔ w.take k = p₀.1) := fun p₀ {w} hgw ↦ by
    change homFirst (FreeMonoid.ofList (tagPrev k w)) = ⟨some p₀⟩ ↔ w.take k = p₀.1
    have hsplit : tagPrev k w =
        (tagPrev k w).take k ++ [(tagPrev k w)[k]'(by rw [length_tagPrev]; omega)] ++
          (tagPrev k w).drop (k + 1) := by
      conv_lhs => rw [← List.take_append_drop k (tagPrev k w),
        List.drop_eq_getElem_cons (by rw [length_tagPrev]; omega)]
      simp
    have hhead_one : homFirst (FreeMonoid.ofList ((tagPrev k w).take k)) = 1 := by
      have hall : ∀ xp ∈ (tagPrev k w).take k, homFirst (FreeMonoid.of xp) = 1 := by
        intro xp hxp
        obtain ⟨r, hr_lt, rfl⟩ := List.getElem_of_mem hxp
        have hr_k : r < k := by rw [List.length_take] at hr_lt; omega
        have hget : ((tagPrev k w).take k)[r]'hr_lt =
            (tagPrev k w)[r]'(by rw [length_tagPrev]; omega) :=
          List.getElem_take
        rw [hget, getElem_tagPrev, FreeMonoid.lift_eval_of]
        dsimp only
        split_ifs with h
        · exfalso; rw [List.length_drop, List.length_take] at h; omega
        · rfl
      have hprod : ∀ U : List Γ, (∀ xp ∈ U, homFirst (FreeMonoid.of xp) = 1) →
          homFirst (FreeMonoid.ofList U) = 1 := by
        intro U; induction U with
        | nil => intro _; rfl
        | cons x U ihU =>
          intro hU
          have h1 : FreeMonoid.ofList (x :: U) = FreeMonoid.of x * FreeMonoid.ofList U := rfl
          rw [h1, map_mul, hU x List.mem_cons_self,
            ihU (fun y hy ↦ hU y (List.mem_cons_of_mem x hy)), one_mul]
      exact hprod _ hall
    have hmid_val : homFirst (FreeMonoid.of ((tagPrev k w)[k]'(by rw [length_tagPrev]; omega))) =
        ⟨some (mkBlock k (w.take k) (by rw [List.length_take]; omega))⟩ := by
      rw [getElem_tagPrev, FreeMonoid.lift_eval_of]
      dsimp only
      split_ifs with h
      · congr 2
        apply Subtype.ext
        simp [mkBlock]
      · exfalso
        rw [Nat.sub_self, List.drop_zero, List.length_take] at h
        omega
    have hleft_abs : ∀ (b : BlockAlphabet α k) (U : List Γ),
        (⟨some b⟩ : FirstLeftMon (BlockAlphabet α k)) * homFirst (FreeMonoid.ofList U) =
          ⟨some b⟩ := fun _ _ ↦ rfl
    conv_lhs => rw [hsplit]
    rw [FreeMonoid.ofList_append, FreeMonoid.ofList_append, map_mul, map_mul, hhead_one, one_mul,
      FreeMonoid.ofList_singleton, hmid_val, hleft_abs]
    exact ⟨fun h ↦ congrArg Subtype.val (Option.some.inj (congrArg FirstLeftMon.val h)),
      fun h ↦ congrArg FirstLeftMon.mk (congrArg some (Subtype.ext h))⟩
  -- Valid path property of `(tagPrev k w).drop k` for `w` of length `≥ k + 1`
  have hedge_of_len : ∀ (a : α) (b : BoundedWord α k) (p' q' : BlockAlphabet α k),
      b.1.length = k → b.1 = p'.1 → nextBlock p' a = q' →
      ∃ hz, edge (a, b) = (Sum.inr ⟨(p', φ a, q'), hz⟩ : C.Mor) := by
    intro a b p' q' hlen hbp hnext
    have hp_eq : (⟨b.1, hlen⟩ : BlockAlphabet α k) = p' := Subtype.ext hbp
    have hq_eq : nextBlock ⟨b.1, hlen⟩ a = q' := hp_eq.symm ▸ hnext
    have hed : edge (a, b) =
        (Sum.inr ⟨(⟨b.1, hlen⟩, φ a, nextBlock ⟨b.1, hlen⟩ a),
          ⟨[a], List.cons_ne_nil a [], hnext_valid ⟨b.1, hlen⟩ a, rfl⟩⟩ : C.Mor) := by
      dsimp only [edge]
      exact dite_eq_left hlen
    rw [hed]
    have htr : ∀ (P Q : BlockAlphabet α k), P = p' → Q = q' → ∀ hv',
        ∃ hz, (Sum.inr ⟨(P, φ a, Q), hv'⟩ : C.Mor) = Sum.inr ⟨(p', φ a, q'), hz⟩ := by
      rintro _ _ rfl rfl hv'; exact ⟨hv', rfl⟩
    exact htr _ _ hp_eq hq_eq _
  have htail_valid : ∀ {w : List α} (hgw : k + 1 ≤ w.length),
      let p₀ := mkBlock k (w.take k) (by rw [List.length_take]; omega)
      let p₁ := mkBlock k (lastLetters k w).1
        (by rw [val_lastLetters, List.length_drop]; omega)
      ∃ (hv : IsValidPath C edge p₀ p₁ ((tagPrev k w).drop k)) (hz : _),
        evalValidPath C edge hv =
          (Sum.inr ⟨(p₀, semEval φ (w.drop k) (drop_ne_nil_of_add_one_le hgw), p₁), hz⟩ :
            C.Mor) := by
    intro w hgw
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hgw
    revert w
    induction d with
    | zero =>
      intro w hgw hd
      have hlen_w : w.length = k + 1 := by omega
      have hdrop_len : ((tagPrev k w).drop k).length = 1 := by
        rw [List.length_drop, length_tagPrev]; omega
      obtain ⟨xp, hxp⟩ := List.length_eq_one_iff.mp hdrop_len
      have hxp_eq : xp = (tagPrev k w)[k]'(by rw [length_tagPrev]; omega) := by
        have h1 := congrArg (fun l : List Γ ↦ l[0]?) hxp
        rw [List.getElem?_drop, Nat.add_zero,
          List.getElem?_eq_getElem (by rw [length_tagPrev]; omega)] at h1
        exact (Option.some.inj h1).symm
      have hk_lt : k < w.length := by omega
      have hwk_drop : w.drop k = [w[k]'hk_lt] := by
        apply List.ext_getElem
        · simp [hlen_w]
        · intro i _ hi₂; simp [show i = 0 by rw [List.length_singleton] at hi₂; omega]
      have hxp_val : xp = (w[k]'hk_lt,
          (⟨w.take k, by rw [List.length_take]; omega⟩ : BoundedWord α k)) := by
        rw [hxp_eq, getElem_tagPrev]
        exact Prod.ext rfl (Subtype.ext (by simp))
      let p₀ := mkBlock k (w.take k) (by rw [List.length_take]; omega)
      let p₁ := mkBlock k (lastLetters k w).1
        (by rw [val_lastLetters, List.length_drop]; omega)
      have hedge_xp : ∃ hz₀, edge xp =
          (Sum.inr ⟨(p₀, φ (w[k]'hk_lt), p₁), hz₀⟩ : C.Mor) := by
        rw [hxp_val]
        refine hedge_of_len (w[k]'hk_lt) _ p₀ p₁ p₀.2 rfl ?_
        apply Subtype.ext
        change (w.take k ++ [w[k]'hk_lt]).drop 1 = w.drop (w.length - k)
        have hw_eq : w.take k ++ [w[k]'hk_lt] = w := by
          conv_rhs => rw [← List.take_append_drop k w, hwk_drop]
        rw [hw_eq, hlen_w, Nat.add_sub_cancel_left]
      obtain ⟨hz₀, hedge_eq⟩ := hedge_xp
      have hv : IsValidPath C edge p₀ p₁ ((tagPrev k w).drop k) := by
        rw [hxp]
        exact (isValidPath_cons C edge p₀ p₁ xp []).mpr
          ⟨by rw [hedge_eq]; rfl, (isValidPath_nil C edge _ _).mpr (by rw [hedge_eq]; rfl)⟩
      have hev_one : evalValidPath C edge hv = edge xp := by
        have h2 : IsValidPath C edge p₀ p₁ [xp] := hxp ▸ hv
        exact (evalValidPath_congr C edge hxp hv h2).trans
          ((evalValidPath_cons C edge h2).trans (C.comp_id (edge xp) _ _))
      have hsem_1 : semEval φ (w.drop k) (drop_ne_nil_of_add_one_le hgw) =
          φ (w[k]'hk_lt) := by
        have hsub : ∀ (L₀ : List α) (hL₀ : L₀ = [w[k]'hk_lt]) (hne : L₀ ≠ []),
            semEval φ L₀ hne = φ (w[k]'hk_lt) := by
          rintro _ rfl _; rfl
        exact hsub _ hwk_drop _
      have htr2 : ∀ (s' : S),
          s' = semEval φ (w.drop k) (drop_ne_nil_of_add_one_le hgw) → ∀ hv',
          ∃ hz, (Sum.inr ⟨(p₀, s', p₁), hv'⟩ : C.Mor) =
            Sum.inr ⟨(p₀, semEval φ (w.drop k) (drop_ne_nil_of_add_one_le hgw), p₁), hz⟩ := by
        rintro _ rfl hv'; exact ⟨hv', rfl⟩
      obtain ⟨hz_f, hfin_eq⟩ := htr2 _ hsem_1.symm hz₀
      exact ⟨hv, hz_f, (hev_one.trans hedge_eq).trans hfin_eq⟩
    | succ d ihd =>
      intro w hgw hd
      have hlen_w : w.length = (k + 1 + d) + 1 := by omega
      have hw_ne : w ≠ [] := List.length_pos_iff.mp (by omega)
      let w_init := w.dropLast
      let a_last := w.getLast hw_ne
      have hw_split : w = w_init ++ [a_last] := (List.dropLast_append_getLast hw_ne).symm
      have hinit_len : w_init.length = k + 1 + d := by
        dsimp [w_init]; rw [List.length_dropLast, hlen_w, Nat.add_sub_cancel]
      have hinit_ge : k + 1 ≤ w_init.length := by omega
      obtain ⟨hv_init, hz_init, hev_init⟩ := ihd hinit_ge hinit_len
      have htake_eq : w.take k = w_init.take k := by
        conv_lhs => rw [hw_split, List.take_append_of_le_length (by omega)]
      have hdrop_tag : (tagPrev k w).drop k =
          (tagPrev k w_init).drop k ++ [(a_last, lastLetters k w_init)] := by
        conv_lhs => rw [hw_split, tagPrev_append_singleton]
        rw [List.drop_append_of_le_length (by rw [length_tagPrev]; omega)]
      let p₀ := mkBlock k (w.take k) (by rw [List.length_take]; omega)
      let p₀_init := mkBlock k (w_init.take k) (by rw [List.length_take]; omega)
      have hp₀_eq : p₀ = p₀_init := Subtype.ext htake_eq
      let p_mid := mkBlock k (lastLetters k w_init).1
        (by rw [val_lastLetters, List.length_drop]; omega)
      let p₁ := mkBlock k (lastLetters k w).1
        (by rw [val_lastLetters, List.length_drop]; omega)
      have hedge_last : ∃ hz_a, edge (a_last, lastLetters k w_init) =
          (Sum.inr ⟨(p_mid, φ a_last, p₁), hz_a⟩ : C.Mor) := by
        refine hedge_of_len a_last (lastLetters k w_init) p_mid p₁ p_mid.2 rfl ?_
        apply Subtype.ext
        have h1 := congrArg Subtype.val (lastLetters_append_singleton k w_init a_last)
        rw [← hw_split] at h1
        change ((lastLetters k w_init).1 ++ [a_last]).drop 1 = (lastLetters k w).1
        rw [← h1]
        dsimp only [val_lastLetters]
        rw [List.length_append,
          show (w_init.drop (w_init.length - k)).length = k by rw [List.length_drop]; omega,
          List.length_singleton, Nat.add_sub_cancel_left]
      obtain ⟨hz_a, hedge_a_eq⟩ := hedge_last
      have hv_step : IsValidPath C edge p_mid p₁ [(a_last, lastLetters k w_init)] :=
        (isValidPath_cons C edge p_mid p₁ (a_last, lastLetters k w_init) []).mpr
          ⟨by rw [hedge_a_eq]; rfl, (isValidPath_nil C edge _ _).mpr (by rw [hedge_a_eq]; rfl)⟩
      have hv_comb₀ : IsValidPath C edge p₀_init p₁
          ((tagPrev k w_init).drop k ++ [(a_last, lastLetters k w_init)]) :=
        (validPath_append C edge).mpr ⟨p_mid, hv_init, hv_step⟩
      have hv_comb : IsValidPath C edge p₀ p₁
          ((tagPrev k w_init).drop k ++ [(a_last, lastLetters k w_init)]) :=
        hp₀_eq.symm ▸ hv_comb₀
      have hv_full : IsValidPath C edge p₀ p₁ ((tagPrev k w).drop k) :=
        hdrop_tag.symm ▸ hv_comb
      have hev_step : evalValidPath C edge hv_step = edge (a_last, lastLetters k w_init) :=
        (evalValidPath_cons C edge hv_step).trans (C.comp_id _ _ _)
      have hev_eq_comb : evalValidPath C edge hv_comb = evalValidPath C edge hv_comb₀ :=
        evalValidPath_heq_endpoints C edge hp₀_eq rfl hv_comb hv_comb₀
      have hev_all := (evalValidPath_congr C edge hdrop_tag hv_full hv_comb).trans
        (hev_eq_comb.trans (evalValidPath_append C edge hv_init hv_step))
      have hdrop_w : w.drop k = w_init.drop k ++ [a_last] := by
        conv_lhs => rw [hw_split, List.drop_append_of_le_length (by omega)]
      have hwinit_drop_ne : w_init.drop k ≠ [] := drop_ne_nil_of_add_one_le hinit_ge
      have hsem_w : semEval φ (w.drop k) (drop_ne_nil_of_add_one_le hgw) =
          semEval φ (w_init.drop k) hwinit_drop_ne * φ a_last := by
        have hsub : ∀ (L₀ : List α) (hL₀ : L₀ = w_init.drop k ++ [a_last]) (hne : L₀ ≠ []),
            semEval φ L₀ hne = semEval φ (w_init.drop k) hwinit_drop_ne *
              semEval φ [a_last] (List.cons_ne_nil a_last []) := by
          rintro _ rfl _; exact semEval_append φ hwinit_drop_ne (List.cons_ne_nil a_last [])
        exact hsub _ hdrop_w _
      have hcomp_inr : ∀ (A B : C.Mor)
          (hA : A = Sum.inr ⟨(p₀_init, semEval φ (w_init.drop k) hwinit_drop_ne, p_mid), hz_init⟩)
          (hB : B = Sum.inr ⟨(p_mid, φ a_last, p₁), hz_a⟩)
          (hc : C.dst A = C.src B),
          ∃ hz_tot, C.comp A B hc =
            (Sum.inr ⟨(p₀, semEval φ (w.drop k) (drop_ne_nil_of_add_one_le hgw), p₁), hz_tot⟩ :
              C.Mor) := by
        rintro _ _ rfl rfl _
        have htr : ∀ (q₀ : BlockAlphabet α k) (s' : S),
            q₀ = p₀ → s' = semEval φ (w.drop k) (drop_ne_nil_of_add_one_le hgw) → ∀ hv',
            ∃ hz_tot, (Sum.inr ⟨(q₀, s', p₁), hv'⟩ : C.Mor) =
              Sum.inr ⟨(p₀, semEval φ (w.drop k) (drop_ne_nil_of_add_one_le hgw), p₁), hz_tot⟩ := by
          rintro _ _ rfl rfl hv'; exact ⟨hv', rfl⟩
        exact htr p₀_init _ hp₀_eq.symm hsem_w.symm _
      obtain ⟨hz_tot, htot_eq⟩ := hcomp_inr _ _ hev_init (hev_step.trans hedge_a_eq) _
      exact ⟨hv_full, hz_tot, hev_all.trans htot_eq⟩
  -- Assemble `L` as `L_short + ⋃_{(t ∈ GoodMor)} (L_ge ⊓ L_first ⊓ L_last ⊓ L_path t)`
  have hp_ne : ∀ b : BlockAlphabet α k, b.1 ≠ [] := fun b ↦
    List.length_pos_iff.mp (by rw [b.2]; omega)
  have _ : Finite C.Mor := C.instFinMor
  let GoodMor := {m : C.Mor // ∃ (p₀ p₁ : BlockAlphabet α k) (s_r : S) (hz : _),
    m = Sum.inr ⟨(p₀, s_r, p₁), hz⟩ ∧ semEval φ p₀.1 (hp_ne p₀) * s_r ∈ F_syn}
  let _ : Fintype GoodMor := Fintype.ofFinite GoodMor
  let p₀_of : GoodMor → BlockAlphabet α k := fun m ↦ Classical.choose m.2
  let p₁_of : GoodMor → BlockAlphabet α k := fun m ↦ Classical.choose (Classical.choose_spec m.2)
  have hm_spec : ∀ m : GoodMor, ∃ (s_r : S) (hz : _),
      m.1 = Sum.inr ⟨(p₀_of m, s_r, p₁_of m), hz⟩ ∧
      semEval φ (p₀_of m).1 (hp_ne (p₀_of m)) * s_r ∈ F_syn :=
    fun m ↦ Classical.choose_spec (Classical.choose_spec m.2)
  have hSUL_m : ∀ m : GoodMor,
      ∃ (r_m : ℕ) (K_m : _root_.Language Γ), IsSUL Γ r_m K_m ∧
        ∀ (W : List Γ) (hW : IsValidPath C edge (p₀_of m) (p₁_of m) W),
          W ∈ K_m ↔ evalValidPath C edge hW = m.1 :=
    fun m ↦ exists_isSUL_validPath_of_locallyDA C hDA_C edge (p₀_of m) (p₁_of m) m.1
  let Km : GoodMor → _root_.Language Γ := fun m ↦
    Classical.choose (Classical.choose_spec (hSUL_m m))
  have hKm_spec : ∀ m : GoodMor,
      (∃ r_m : ℕ, IsSUL Γ r_m (Km m)) ∧
      ∀ (W : List Γ) (hW : IsValidPath C edge (p₀_of m) (p₁_of m) W),
        W ∈ Km m ↔ evalValidPath C edge hW = m.1 := fun m ↦ by
    have hs := Classical.choose_spec (Classical.choose_spec (hSUL_m m))
    exact ⟨⟨_, hs.1⟩, hs.2⟩
  let piece : GoodMor → _root_.Language α := fun m ↦
    let K := Km m
    let stripHom : FreeMonoid Γ →* K.SyntacticMonoid :=
      FreeMonoid.lift fun xp ↦
        if xp.2.1.length < k then 1 else K.homSyntacticMonoid (FreeMonoid.of xp)
    let FK : Set K.SyntacticMonoid := (K.homSyntacticMonoid ∘ FreeMonoid.ofList) '' K
    let L'_m : _root_.Language Γ := (stripHom ∘ FreeMonoid.ofList) ⁻¹' FK
    L_ge ⊓ {w | tagPrev k w ∈ L_first_tag (p₀_of m)} ⊓
      {w | lastLetters k w ∈ ({⟨(p₁_of m).1, le_of_eq (p₁_of m).2⟩} : Set (BoundedWord α k))} ⊓
      {w | tagPrev k w ∈ L'_m}
  have hpiece_dw : ∀ m : GoodMor, DelayWreathLang α MonoidVariety.da (piece m) := fun m ↦ by
    obtain ⟨r_m, hKm_sul⟩ := (hKm_spec m).1
    have hK_reg : (Km m).IsRegular := hKm_sul.isRegular
    have _ : Finite (Km m).SyntacticMonoid :=
      (_root_.Language.IsRegular.iff_finite_syntacticMonoid (Km m)).mp hK_reg
    have hK_da : MonoidVariety.da.Contains (Km m).SyntacticMonoid :=
      MonoidVariety.contains_mono (daParamVariety_le_da r_m)
        (daParamVariety_contains_syntacticMonoid hKm_sul)
    let stripHom : FreeMonoid Γ →* (Km m).SyntacticMonoid :=
      FreeMonoid.lift fun xp ↦
        if xp.2.1.length < k then 1 else (Km m).homSyntacticMonoid (FreeMonoid.of xp)
    let FK : Set (Km m).SyntacticMonoid :=
      ((Km m).homSyntacticMonoid ∘ FreeMonoid.ofList) '' (Km m)
    let L'_m : _root_.Language Γ := (stripHom ∘ FreeMonoid.ofList) ⁻¹' FK
    have hL'_reg : L'_m.IsRegular := _root_.Language.IsRegular.of_finite_monoid stripHom FK
    have hL'_da : MonoidVariety.da.Contains L'_m.SyntacticMonoid :=
      MonoidVariety.da.contains_of_divides hK_da
        (PaperLib.Language.syntacticMonoid_divides_of_recognizes stripHom FK rfl)
    exact .inter (.inter (.inter hL_ge_dw (hL_first_dw (p₀_of m))) (.of_last_letters k _))
      (.of_tagged k hL'_reg hL'_da)
  have hstrip_eq : ∀ (m : GoodMor) {w : List α} (hgw : k + 1 ≤ w.length),
      let K := Km m
      let stripHom : FreeMonoid Γ →* K.SyntacticMonoid :=
        FreeMonoid.lift fun xp ↦
          if xp.2.1.length < k then 1 else K.homSyntacticMonoid (FreeMonoid.of xp)
      let FK : Set K.SyntacticMonoid := (K.homSyntacticMonoid ∘ FreeMonoid.ofList) '' K
      stripHom (FreeMonoid.ofList (tagPrev k w)) ∈ FK ↔ (tagPrev k w).drop k ∈ K := by
    intro m w hgw K stripHom FK
    have hsplit : tagPrev k w = (tagPrev k w).take k ++ (tagPrev k w).drop k :=
      (List.take_append_drop k (tagPrev k w)).symm
    have hhead : stripHom (FreeMonoid.ofList ((tagPrev k w).take k)) = 1 := by
      have hall : ∀ xp ∈ (tagPrev k w).take k, stripHom (FreeMonoid.of xp) = 1 := by
        intro xp hxp
        obtain ⟨r, hr_lt, rfl⟩ := List.getElem_of_mem hxp
        have hr_k : r < k := by rw [List.length_take] at hr_lt; omega
        have hget : ((tagPrev k w).take k)[r]'hr_lt =
            (tagPrev k w)[r]'(by rw [length_tagPrev]; omega) :=
          List.getElem_take
        rw [hget, getElem_tagPrev, FreeMonoid.lift_eval_of]
        dsimp only
        split_ifs with h
        · rfl
        · exfalso; rw [List.length_drop, List.length_take] at h; omega
      have hprod : ∀ U : List Γ, (∀ xp ∈ U, stripHom (FreeMonoid.of xp) = 1) →
          stripHom (FreeMonoid.ofList U) = 1 := by
        intro U; induction U with
        | nil => intro _; rfl
        | cons x U ihU =>
          intro hU
          have h1 : FreeMonoid.ofList (x :: U) = FreeMonoid.of x * FreeMonoid.ofList U := rfl
          rw [h1, map_mul, hU x List.mem_cons_self,
            ihU (fun y hy ↦ hU y (List.mem_cons_of_mem x hy)), one_mul]
      exact hprod _ hall
    have htail : stripHom (FreeMonoid.ofList ((tagPrev k w).drop k)) =
        K.homSyntacticMonoid (FreeMonoid.ofList ((tagPrev k w).drop k)) := by
      have hall : ∀ xp ∈ (tagPrev k w).drop k,
          stripHom (FreeMonoid.of xp) = K.homSyntacticMonoid (FreeMonoid.of xp) := by
        intro xp hxp
        obtain ⟨r, hr_lt, rfl⟩ := List.getElem_of_mem hxp
        have hr_L : k + r < w.length := by rw [List.length_drop, length_tagPrev] at hr_lt; omega
        have hget : ((tagPrev k w).drop k)[r]'hr_lt =
            (tagPrev k w)[k + r]'(by simp [hr_L]) := List.getElem_drop
        rw [hget, getElem_tagPrev]
        conv_lhs => rw [FreeMonoid.lift_eval_of]
        dsimp only
        split_ifs with h
        · exfalso; rw [List.length_drop, List.length_take] at h; omega
        · rfl
      have hprod : ∀ U : List Γ,
          (∀ xp ∈ U, stripHom (FreeMonoid.of xp) = K.homSyntacticMonoid (FreeMonoid.of xp)) →
          stripHom (FreeMonoid.ofList U) = K.homSyntacticMonoid (FreeMonoid.ofList U) := by
        intro U; induction U with
        | nil => intro _; rfl
        | cons x U ihU =>
          intro hU
          have h1 : FreeMonoid.ofList (x :: U) = FreeMonoid.of x * FreeMonoid.ofList U := rfl
          rw [h1, map_mul, map_mul, hU x List.mem_cons_self,
            ihU (fun y hy ↦ hU y (List.mem_cons_of_mem x hy))]
      exact hprod _ hall
    conv_lhs => rw [hsplit]
    rw [FreeMonoid.ofList_append, map_mul, hhead, one_mul, htail]
    refine ⟨?_, fun hmem ↦ ⟨_, hmem, rfl⟩⟩
    rintro ⟨Y, hY, heq⟩
    have hmy := (_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp heq) [] []
    simp only [List.nil_append, List.append_nil] at hmy
    exact hmy.mp hY
  let L_pieces : _root_.Language α := {w | ∃ m : GoodMor, w ∈ piece m}
  have hL_eq : L = L_short + L_pieces := by
    ext w
    rw [_root_.Language.mem_add]
    change w ∈ L ↔ w ∈ L_short ∨ ∃ m : GoodMor, w ∈ piece m
    rw [hL_short_iff]
    rcases le_or_gt w.length k with hle | hgt
    · refine ⟨fun hwL ↦ Or.inl ⟨hle, hwL⟩, fun h ↦ ?_⟩
      rcases h with ⟨_, hwL⟩ | ⟨m, hwm⟩
      · exact hwL
      · have hge : k + 1 ≤ w.length := (hL_ge_iff w).mp hwm.1.1.1
        omega
    · have hge : k + 1 ≤ w.length := hgt
      have hw_ne : w ≠ [] := List.length_pos_iff.mp (by omega)
      have hw_drop_ne : w.drop k ≠ [] := drop_ne_nil_of_add_one_le hge
      have hw_split : w = w.take k ++ w.drop k := (List.take_append_drop k w).symm
      constructor
      · intro hwL
        right
        obtain ⟨hv, hz, hev⟩ := htail_valid hge
        let p₀ := mkBlock k (w.take k) (by rw [List.length_take]; omega)
        let p₁ := mkBlock k (lastLetters k w).1
          (by rw [val_lastLetters, List.length_drop]; omega)
        let s_r := semEval φ (w.drop k) hw_drop_ne
        have hsem_prod : semEval φ p₀.1 (hp_ne p₀) * s_r ∈ F_syn := by
          have hsub : ∀ (L₀ : List α) (hL₀ : L₀ = p₀.1 ++ w.drop k) (hne : L₀ ≠ []),
              semEval φ L₀ hne = semEval φ p₀.1 (hp_ne p₀) * s_r := by
            rintro _ rfl _; exact semEval_append φ (hp_ne p₀) hw_drop_ne
          rw [← hsub w hw_split hw_ne]
          exact (hmemL_iff hw_ne).mp hwL
        let m : GoodMor := ⟨Sum.inr ⟨(p₀, s_r, p₁), hz⟩, p₀, p₁, s_r, hz, rfl, hsem_prod⟩
        have hp₀_m : p₀_of m = p₀ := by
          obtain ⟨s_r', hz', hm_eq, _⟩ := hm_spec m
          exact (Prod.mk.inj (congrArg Subtype.val (Sum.inr.inj hm_eq))).1.symm
        have hp₁_m : p₁_of m = p₁ := by
          obtain ⟨s_r', hz', hm_eq, _⟩ := hm_spec m
          exact (Prod.mk.inj (Prod.mk.inj (congrArg Subtype.val (Sum.inr.inj hm_eq))).2).2.symm
        refine ⟨m, ⟨⟨(hL_ge_iff w).mpr hge, ?_⟩, ?_⟩, ?_⟩
        · change tagPrev k w ∈ L_first_tag (p₀_of m)
          rw [hL_first_iff (p₀_of m) hge, hp₀_m]; rfl
        · change lastLetters k w = ⟨(p₁_of m).1, le_of_eq (p₁_of m).2⟩
          rw [hp₁_m]
          exact Subtype.ext rfl
        · refine (hstrip_eq m hge).mpr ?_
          have hv_m : IsValidPath C edge (p₀_of m) (p₁_of m) ((tagPrev k w).drop k) := by
            rw [hp₀_m, hp₁_m]; exact hv
          refine ((hKm_spec m).2 _ hv_m).mpr ?_
          have hev_m := evalValidPath_heq_endpoints C edge hp₀_m hp₁_m hv_m hv
          rw [hev_m, hev]
      · rintro (⟨hle, _⟩ | ⟨m, ⟨⟨_, hfirst⟩, hlast⟩, htag⟩)
        · omega
        · obtain ⟨s_r, hz_m, hm_eq, hF_m⟩ := hm_spec m
          have htake_p₀ : w.take k = (p₀_of m).1 := (hL_first_iff (p₀_of m) hge).mp hfirst
          have hlast_p₁ : (lastLetters k w).1 = (p₁_of m).1 :=
            congrArg Subtype.val (show lastLetters k w = _ from hlast)
          obtain ⟨hv, hz_w, hev_w⟩ := htail_valid hge
          let p₀ := mkBlock k (w.take k) (by rw [List.length_take]; omega)
          let p₁ := mkBlock k (lastLetters k w).1
            (by rw [val_lastLetters, List.length_drop]; omega)
          have hp₀_eq : p₀ = p₀_of m := Subtype.ext htake_p₀
          have hp₁_eq : p₁ = p₁_of m := Subtype.ext hlast_p₁
          have hv_m : IsValidPath C edge (p₀_of m) (p₁_of m) ((tagPrev k w).drop k) := by
            rw [← hp₀_eq, ← hp₁_eq]; exact hv
          have hdrop_in_Km : (tagPrev k w).drop k ∈ Km m := (hstrip_eq m hge).mp htag
          have hev_m_eq : evalValidPath C edge hv_m = m.1 :=
            ((hKm_spec m).2 _ hv_m).mp hdrop_in_Km
          have hev_same := evalValidPath_heq_endpoints C edge hp₀_eq.symm hp₁_eq.symm hv_m hv
          rw [hev_same, hev_w, hm_eq] at hev_m_eq
          have hsr_eq : semEval φ (w.drop k) hw_drop_ne = s_r :=
            (Prod.mk.inj (Prod.mk.inj (congrArg Subtype.val (Sum.inr.inj hev_m_eq))).2).1
          apply (hmemL_iff hw_ne).mpr
          have hsub : ∀ (L₀ : List α) (hL₀ : L₀ = (p₀_of m).1 ++ w.drop k) (hne : L₀ ≠ []),
              semEval φ L₀ hne = semEval φ (p₀_of m).1 (hp_ne (p₀_of m)) *
                semEval φ (w.drop k) hw_drop_ne := by
            rintro _ rfl _; exact semEval_append φ (hp_ne (p₀_of m)) hw_drop_ne
          rw [hsub w (by rw [← htake_p₀]; exact hw_split) hw_ne, hsr_eq]
          exact hF_m
  change DelayWreathLang α MonoidVariety.da L
  rw [hL_eq]
  exact .union hL_short_dw (delayWreathLang_exists_fintype hpiece_dw)

/-! ### 2. Theorem 4.1 (`P(DA) ∩ Reg = L(QDA)`) and Non-Vacuity Witness -/

/-- **Theorem 4.1 (`\label{thm:Regular_languages_programs_over_DA}`, Section 4, p. 13)**:
for every finite non-empty alphabet `α`, the regular languages recognized by polynomial-length
programs over monoids in `DA` are exactly the `QDA`-languages:
`ProgVariety α MonoidVariety.da ∩ {L | L.IsRegular} = QuasiLang α MonoidVariety.da`. -/
theorem thm_da (α : Type) [Finite α] [Nonempty α] :
    ProgVariety α MonoidVariety.da ∩ {L | L.IsRegular} =
      QuasiLang α MonoidVariety.da :=
  prog_inter_reg_eq_quasi_of_isLocal_isSpVariety isLocal_da isSpVariety_da α

/-- Non-vacuity and strict separation witness for **Theorem 4.1**: the even-length language
`{w : List Bool | w.length % 2 = 0}` belongs to
`ProgVariety Bool MonoidVariety.da ∩ {L | L.IsRegular} = QuasiLang Bool MonoidVariety.da`, is
non-trivial (`[]` is in the language while `[true]` is not), and lies strictly outside
`VarietyLang Bool MonoidVariety.da` (`L(DA)`). -/
theorem thm_da_nonvacuous_witness :
    ∃ L : _root_.Language Bool,
      [] ∈ L ∧ [true] ∉ L ∧
      L ∈ ProgVariety Bool MonoidVariety.da ∩ {K | K.IsRegular} ∧
      L ∈ QuasiLang Bool MonoidVariety.da ∧
      L ∉ VarietyLang Bool MonoidVariety.da := by
  let L : _root_.Language Bool :=
    {w : List Bool | (⟨w.length % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) ∈
      ({⟨0, by decide⟩} : Set (Fin 2))}
  have hmod : ModWreathLang Bool MonoidVariety.da L :=
    .of_length_mod (by decide : 0 < 2) {⟨0, by decide⟩}
  obtain ⟨hprog, hreg_L, hquasi⟩ := modWreathLang_subset_prog_and_quasi hmod
  refine ⟨L, rfl, fun h ↦ by have h1 : (1 : ℕ) = 0 := congrArg Fin.val h; omega,
    ⟨hprog, hreg_L⟩, hquasi, ?_⟩
  rintro ⟨hreg, hDA_syn⟩
  let M := L.SyntacticMonoid
  have _ : Finite M := (_root_.Language.IsRegular.iff_finite_syntacticMonoid L).mp hreg
  have hIsDA : IsDA M := (MonoidVariety.contains_da_iff M).mp hDA_syn
  have hAper : IsAperiodic M := hIsDA.isAperiodic
  let ω := Semigroup.idempotentPower M
  let x : M := L.homSyntacticMonoid (FreeMonoid.of true)
  have hx_eq : x ^ (2 * ω) = x ^ (2 * ω + 1) := by
    have h2 : x ^ (2 * ω) = x ^ ω := by
      rw [Nat.mul_comm, pow_mul]
      exact pow_eq_self_of_isIdempotentElem (isIdempotentElem_pow_idempotentPower x) (by decide)
    rw [pow_succ, h2, ← pow_succ, ← hAper x]
  have hpow_rep : ∀ m : ℕ,
      L.homSyntacticMonoid (FreeMonoid.ofList (List.replicate m true)) = x ^ m := by
    intro m; induction m with
    | zero => rfl
    | succ m ihm =>
      rw [List.replicate_succ', FreeMonoid.ofList_append, map_mul, ihm, pow_succ]
      rfl
  rw [← hpow_rep (2 * ω), ← hpow_rep (2 * ω + 1)] at hx_eq
  have hmy := (_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp hx_eq) [] []
  simp only [List.nil_append, List.append_nil] at hmy
  have h_even : List.replicate (2 * ω) true ∈ L := by
    change (⟨(List.replicate (2 * ω) true).length % 2, _⟩ : Fin 2) = ⟨0, by decide⟩
    ext; simp
  have h_odd : List.replicate (2 * ω + 1) true ∈ L := hmy.mp h_even
  have h_mod1 : ((List.replicate (2 * ω + 1) true).length % 2) = 0 :=
    Fin.ext_iff.mp h_odd
  rw [List.length_replicate] at h_mod1
  omega

end Papers.arxiv_2101_07495
