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

public import Papers.arxiv_2101_07495.DelayWreath

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Semigroup Program Closure over `V * D` (`arXiv:2101.07495`, Section 3.1)

Under standard Lean axioms, this module formalizes the closure machinery for programs over the
delay semigroup variety `V * D` (`delaySemigroupVariety V`) used in Proposition 3.1
(`\label{prop-pv}`, Péladeau–Straubing–Thérien, 1997):

* `ne_trivial_of_isPSemigroupVariety_delay`: if `delaySemigroupVariety V` (`V * D`) is a
  `p`-variety of semigroups, then `V ≠ MonoidVariety.trivial`.
* Closure of `ProgSemigroupVariety _ (delaySemigroupVariety V)` (`P(V * D)`) under Boolean
  operations, two-sided quotients, and non-empty *lm*-morphisms via two-sided `nop`-padded
  semigroup programs.
-/

public section

namespace Papers.arxiv_2101_07495

open PaperLib Cslib Cslib.BranchingPrograms

/-! ### 1. Non-Triviality of `V` When `V * D` is a `p`-Variety of Semigroups -/

@[ext]
private structure RightZeroBool where
  val : Bool
  deriving DecidableEq

private instance instFiniteRightZeroBool : Finite RightZeroBool :=
  Finite.of_injective RightZeroBool.val fun _ _ ↦ RightZeroBool.ext

private instance instNonemptyRightZeroBool : Nonempty RightZeroBool := ⟨⟨false⟩⟩

private instance instSemigroupRightZeroBool : Semigroup RightZeroBool where
  mul _ y := y
  mul_assoc _ _ _ := rfl

private lemma contains_rightZeroBool_delay (V : MonoidVariety) :
    (delaySemigroupVariety V).Contains RightZeroBool := by
  let b₀ : BoundedWord Bool 1 := ⟨[true], by simp⟩
  let K : _root_.Language Bool := {w | lastLetters 1 w ∈ ({b₀} : Set _)}
  have hK : DelayWreathLang Bool V K := .of_last_letters 1 {b₀}
  have hWK := delaySemigroupVariety_contains_of_delayWreath hK
  let f : RightZeroBool →ₙ* SyntacticSemigroup K :=
    { toFun := fun b ↦ ⟨K.homSyntacticMonoid (FreeMonoid.ofList [b.val]),
        [b.val], List.cons_ne_nil _ _, rfl⟩
      map_mul' := fun b₁ b₂ ↦ Subtype.ext <| by
        change K.homSyntacticMonoid (FreeMonoid.ofList [b₂.val]) =
          K.homSyntacticMonoid (FreeMonoid.ofList [b₁.val]) *
            K.homSyntacticMonoid (FreeMonoid.ofList [b₂.val])
        rw [← map_mul, ← FreeMonoid.ofList_append]
        apply _root_.Language.homSyntacticMonoid_iff_myhillCongruence.mpr
        intro x y
        change lastLetters 1 (x ++ [b₂.val] ++ y) = b₀ ↔
          lastLetters 1 (x ++ ([b₁.val] ++ [b₂.val]) ++ y) = b₀
        have hlast1 : ∀ (u : List Bool) (c : Bool) (y' : List Bool),
            lastLetters 1 (u ++ (c :: y')) = lastLetters 1 (c :: y') := fun u c y' ↦ by
          apply Subtype.ext
          dsimp [val_lastLetters]
          have ha : (u ++ (c :: y')).length - 1 = u.length + y'.length := by simp
          rw [ha, drop_add_eq, List.drop_left]
        have h1 : x ++ [b₂.val] ++ y = x ++ (b₂.val :: y) := by simp
        have h2 : x ++ ([b₁.val] ++ [b₂.val]) ++ y = (x ++ [b₁.val]) ++ (b₂.val :: y) := by simp
        rw [h1, h2, hlast1 x b₂.val y, hlast1 (x ++ [b₁.val]) b₂.val y] }
  have hf_inj : Function.Injective f := fun b₁ b₂ hEq ↦ by
    have hmy := (_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp
      (congrArg Subtype.val hEq)) [] []
    simp only [List.nil_append, List.append_nil] at hmy
    cases b₁ with | mk v₁ =>
    cases b₂ with | mk v₂ =>
    cases v₁ <;> cases v₂
    · rfl
    · exfalso
      have ht : [true] ∈ K := by apply Subtype.ext; rfl
      have hf : [false] ∈ K := hmy.mpr ht
      have := congrArg Subtype.val hf
      simp [b₀, val_lastLetters] at this
    · exfalso
      have ht : [true] ∈ K := by apply Subtype.ext; rfl
      have hf : [false] ∈ K := hmy.mp ht
      have := congrArg Subtype.val hf
      simp [b₀, val_lastLetters] at this
    · rfl
  classical
  let U : Subsemigroup (SyntacticSemigroup K) :=
    { carrier := Set.range f
      mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul f a b⟩ }
  let invF : U →ₙ* RightZeroBool :=
    { toFun := fun u ↦ Classical.choose u.2
      map_mul' := fun u₁ u₂ ↦ hf_inj <| by
        rw [map_mul, Classical.choose_spec u₁.2, Classical.choose_spec u₂.2,
          Classical.choose_spec (U.mul_mem u₁.2 u₂.2)] }
  exact (delaySemigroupVariety V).contains_of_divides hWK
    ⟨U, invF, fun b ↦ ⟨⟨f b, b, rfl⟩, hf_inj (Classical.choose_spec (⟨f b, b, rfl⟩ : U).2)⟩⟩

/-- If `delaySemigroupVariety V` (`V * D`) is a `p`-variety of semigroups, then
`V ≠ MonoidVariety.trivial`. -/
theorem ne_trivial_of_isPSemigroupVariety_delay {V : MonoidVariety}
    (hW : IsPSemigroupVariety (delaySemigroupVariety V)) : V ≠ MonoidVariety.trivial := by
  intro htriv
  subst htriv
  have hRZ := contains_rightZeroBool_delay MonoidVariety.trivial
  have hWLZ : (delaySemigroupVariety MonoidVariety.trivial).Contains LeftZeroBool := by
    apply hW LeftZeroBool
    rintro L ⟨F, hLF⟩
    refine ⟨RightZeroBool, inferInstance, inferInstance, inferInstance, hRZ, fun _ ↦ 1,
      polynomiallyBounded_iff_le.mpr ⟨1, 0, fun _ ↦ by simp⟩, fun n hn ↦ ?_⟩
    let P : SemigroupProgram (Fin n) LeftZeroBool RightZeroBool :=
      ⟨⟨⟨0, hn⟩, fun a ↦ ⟨a.val⟩⟩, []⟩
    refine ⟨P, {r | (⟨r.val⟩ : LeftZeroBool) ∈ F}, fun x ↦ ?_, le_rfl⟩
    rw [Language.slice_eq_true_iff, hLF]
    have hhead : ∀ (m : ℕ) (hm : 0 < m) (y : Fin m → LeftZeroBool),
        SemigroupWithOne.evalMorph LeftZeroBool (FreeMonoid.ofList (List.ofFn y)) =
          SemigroupWithOne.coeHom LeftZeroBool (y ⟨0, hm⟩) := by
      intro m; induction m with
      | zero => intro hm; omega
      | succ m ih =>
        intro _ y
        rcases Nat.eq_zero_or_pos m with rfl | hm'
        · exact SemigroupWithOne.evalMorph_of (y 0)
        · rw [List.ofFn_succ, ← List.singleton_append, FreeMonoid.ofList_append, map_mul,
            show FreeMonoid.ofList [y 0] = FreeMonoid.of (y 0) from rfl,
            SemigroupWithOne.evalMorph_of, ih hm' (fun i ↦ y i.succ), ← map_mul]
          rfl
    have hne : List.ofFn x ≠ [] := by
      intro hnil; have := congrArg List.length hnil
      rw [List.length_ofFn, List.length_nil] at this; omega
    change (List.ofFn x ≠ [] ∧
      SemigroupWithOne.evalMorph LeftZeroBool (FreeMonoid.ofList (List.ofFn x)) ∈
        SemigroupWithOne.coeHom LeftZeroBool '' F) ↔
      (⟨(P.eval x).val⟩ : LeftZeroBool) ∈ F
    rw [hhead n hn x]
    dsimp only [P]
    rw [SemigroupProgram.eval_singleton]
    dsimp [Instruction.eval]
    simp only [hne, not_false_eq_true, true_and, Set.mem_image,
      SemigroupWithOne.coeHom_injective.eq_iff, exists_eq_right]
  let W_def : SemigroupVariety :=
    { carrier := {x | ∀ (a e : FinCarrier (x.1 + 1)),
        @IsIdempotentElem _ x.2.toMul e → @HMul.hMul _ _ _ (@instHMul _ x.2.toMul) a e = e}
      unit_mem := fun _ ⟨a⟩ ⟨e⟩ _ ↦
        congrArg FinCarrier.mk (Fin.ext (by have := a.isLt; have := e.isLt; dsimp at *; omega))
      div_closed := fun instM instN hN hdiv a e he ↦ by
        let _ : Semigroup (FinCarrier _) := instM
        let _ : Semigroup (FinCarrier _) := instN
        rcases hdiv with ⟨U, g, hg⟩
        obtain ⟨ua, rfl⟩ := hg a
        obtain ⟨ue, hue⟩ := hg e
        let ω := Semigroup.idempotentPower U
        let fU := Semigroup.powSucc ue (ω - 1)
        have hfU : IsIdempotentElem fU.1 :=
          congrArg Subtype.val (Semigroup.isIdempotentElem_powSucc_idempotentPower U ue)
        have hgf : g fU = e := by
          dsimp [fU]
          rw [Semigroup.map_powSucc, hue]
          exact Semigroup.powSucc_eq_self_of_isIdempotentElem he (ω - 1)
        have hUeq : ua * fU = fU := Subtype.ext (hN ua.1 fU.1 hfU)
        calc
          g ua * e = g ua * g fU := by rw [hgf]
          _ = g (ua * fU) := (map_mul g ua fU).symm
          _ = g fU := by rw [hUeq]
          _ = e := hgf
      prod_closed := fun instM instN instP hM hN hdiv ↦ by
        let _ : Semigroup (FinCarrier _) := instM
        let _ : Semigroup (FinCarrier _) := instN
        let _ : Semigroup (FinCarrier _) := instP
        have hMN : ∀ a e : FinCarrier _ × FinCarrier _, IsIdempotentElem e → a * e = e :=
          fun a e he ↦ Prod.ext
            (hM a.1 e.1 (show e.1 * e.1 = e.1 from congrArg Prod.fst he))
            (hN a.2 e.2 (show e.2 * e.2 = e.2 from congrArg Prod.snd he))
        intro a e he
        rcases hdiv with ⟨U, g, hg⟩
        obtain ⟨ua, rfl⟩ := hg a
        obtain ⟨ue, hue⟩ := hg e
        let ω := Semigroup.idempotentPower U
        let fU := Semigroup.powSucc ue (ω - 1)
        have hfU : IsIdempotentElem fU.1 :=
          congrArg Subtype.val (Semigroup.isIdempotentElem_powSucc_idempotentPower U ue)
        have hgf : g fU = e := by
          dsimp [fU]
          rw [Semigroup.map_powSucc, hue]
          exact Semigroup.powSucc_eq_self_of_isIdempotentElem he (ω - 1)
        have hUeq : ua * fU = fU := Subtype.ext (hMN ua.1 fU.1 hfU)
        calc
          g ua * e = g ua * g fU := by rw [hgf]
          _ = g (ua * fU) := (map_mul g ua fU).symm
          _ = g fU := by rw [hUeq]
          _ = e := hgf }
  have htriv_last : ∀ {m : ℕ} {K : _root_.Language (Fin (m + 1))},
      DelayWreathLang (Fin (m + 1)) MonoidVariety.trivial K →
      ∃ d : ℕ, 0 < d ∧ ∀ u₁ u₂ : List (Fin (m + 1)),
        lastLetters d u₁ = lastLetters d u₂ → (u₁ ∈ K ↔ u₂ ∈ K) := by
    intro m K hK
    induction hK with
    | of_last_letters k S =>
      refine ⟨k + 1, Nat.succ_pos k, fun u₁ u₂ hEq ↦ ?_⟩
      have hdrop : ∀ u : List (Fin (m + 1)),
          lastLetters k u = lastLetters k (lastLetters (k + 1) u).1 := fun u ↦ by
        apply Subtype.ext; dsimp only [val_lastLetters]
        rcases le_or_gt u.length (k + 1) with hle | hgt
        · rw [show u.length - (k + 1) = 0 by omega, List.drop_zero]
        · rw [List.length_drop, show u.length - (u.length - (k + 1)) - k = 1 by omega,
            show u.length - k = (u.length - (k + 1)) + 1 by omega, drop_add_eq]
      change lastLetters k u₁ ∈ S ↔ lastLetters k u₂ ∈ S
      rw [hdrop u₁, hdrop u₂, hEq]
    | @of_tagged k L' hreg hV =>
      have _ : Finite L'.SyntacticMonoid :=
        (_root_.Language.IsRegular.iff_finite_syntacticMonoid L').mp hreg
      have _ : Subsingleton L'.SyntacticMonoid :=
        (MonoidVariety.contains_trivial_iff _).mp hV
      refine ⟨1, Nat.one_pos, fun u₁ u₂ _ ↦ ?_⟩
      have hEq : L'.homSyntacticMonoid (FreeMonoid.ofList (tagPrev k u₁)) =
          L'.homSyntacticMonoid (FreeMonoid.ofList (tagPrev k u₂)) := Subsingleton.elim _ _
      have hmy := (_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp hEq) [] []
      simp only [List.nil_append, List.append_nil] at hmy
      exact hmy
    | union _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨d₁, hd₁, h₁⟩
      rcases ih₂ with ⟨d₂, _, h₂⟩
      refine ⟨max d₁ d₂, lt_of_lt_of_le hd₁ (Nat.le_max_left d₁ d₂), fun u₁ u₂ hEq ↦ ?_⟩
      have hle_last : ∀ {c : ℕ}, c ≤ max d₁ d₂ →
          lastLetters c u₁ = lastLetters c u₂ := fun {c} hc ↦ by
        have hdrop : ∀ u : List (Fin (m + 1)),
            lastLetters c u = lastLetters c (lastLetters (max d₁ d₂) u).1 := fun u ↦ by
          apply Subtype.ext; dsimp only [val_lastLetters]
          rcases le_or_gt u.length (max d₁ d₂) with hle | hgt
          · rw [show u.length - max d₁ d₂ = 0 by omega, List.drop_zero]
          · rw [List.length_drop, show u.length - (u.length - max d₁ d₂) - c =
                max d₁ d₂ - c by omega,
              show u.length - c = (u.length - max d₁ d₂) + (max d₁ d₂ - c) by omega,
              drop_add_eq]
        rw [hdrop u₁, hdrop u₂, hEq]
      exact (_root_.Language.mem_add _ _ u₁).trans
        ((or_congr (h₁ u₁ u₂ (hle_last (Nat.le_max_left d₁ d₂)))
          (h₂ u₁ u₂ (hle_last (Nat.le_max_right d₁ d₂)))).trans
          (_root_.Language.mem_add _ _ u₂).symm)
    | inter _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨d₁, hd₁, h₁⟩
      rcases ih₂ with ⟨d₂, _, h₂⟩
      refine ⟨max d₁ d₂, lt_of_lt_of_le hd₁ (Nat.le_max_left d₁ d₂), fun u₁ u₂ hEq ↦ ?_⟩
      have hle_last : ∀ {c : ℕ}, c ≤ max d₁ d₂ →
          lastLetters c u₁ = lastLetters c u₂ := fun {c} hc ↦ by
        have hdrop : ∀ u : List (Fin (m + 1)),
            lastLetters c u = lastLetters c (lastLetters (max d₁ d₂) u).1 := fun u ↦ by
          apply Subtype.ext; dsimp only [val_lastLetters]
          rcases le_or_gt u.length (max d₁ d₂) with hle | hgt
          · rw [show u.length - max d₁ d₂ = 0 by omega, List.drop_zero]
          · rw [List.length_drop, show u.length - (u.length - max d₁ d₂) - c =
                max d₁ d₂ - c by omega,
              show u.length - c = (u.length - max d₁ d₂) + (max d₁ d₂ - c) by omega,
              drop_add_eq]
        rw [hdrop u₁, hdrop u₂, hEq]
      exact and_congr (h₁ u₁ u₂ (hle_last (Nat.le_max_left d₁ d₂)))
        (h₂ u₁ u₂ (hle_last (Nat.le_max_right d₁ d₂)))
  have hle_def : delaySemigroupVariety MonoidVariety.trivial ≤ W_def := by
    refine sInf_le ?_
    intro m K hK
    obtain ⟨d, hd_pos, hd⟩ := htriv_last hK
    have hreg : K.IsRegular := delayWreathLang_isRegular hK
    have _ : Finite K.SyntacticMonoid :=
      (_root_.Language.IsRegular.iff_finite_syntacticMonoid K).mp hreg
    have hSK : ∀ a e : SyntacticSemigroup K, IsIdempotentElem e → a * e = e := by
      intro a e he
      rcases a with ⟨qa, ua, _, rfl⟩
      rcases e with ⟨qe, ue, hue_ne, rfl⟩
      have hpow_eq : ∀ k : ℕ,
          K.homSyntacticMonoid (FreeMonoid.ofList ((List.replicate (k + 1) ue).flatten)) =
            K.homSyntacticMonoid (FreeMonoid.ofList ue) := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          rw [List.replicate_succ, List.flatten_cons, FreeMonoid.ofList_append, map_mul, ih]
          exact congrArg Subtype.val he
      let ued := (List.replicate d ue).flatten
      have hued_len : d ≤ ued.length := by
        have h1 : ∀ r : ℕ, r ≤ (List.replicate r ue).flatten.length := by
          intro r; induction r with
          | zero => exact Nat.zero_le 0
          | succ r ih =>
            rw [List.replicate_succ, List.flatten_cons, List.length_append]
            have := List.length_pos_iff.mpr hue_ne; omega
        exact h1 d
      have hued_eq : K.homSyntacticMonoid (FreeMonoid.ofList ued) =
          K.homSyntacticMonoid (FreeMonoid.ofList ue) := by
        have := hpow_eq (d - 1)
        rwa [Nat.sub_add_cancel hd_pos] at this
      apply Subtype.ext
      change K.homSyntacticMonoid (FreeMonoid.ofList ua) *
          K.homSyntacticMonoid (FreeMonoid.ofList ue) =
        K.homSyntacticMonoid (FreeMonoid.ofList ue)
      rw [← hued_eq, ← map_mul, ← FreeMonoid.ofList_append]
      apply _root_.Language.homSyntacticMonoid_iff_myhillCongruence.mpr
      intro x y
      apply hd
      apply Subtype.ext; dsimp only [val_lastLetters]
      have h1 : (x ++ (ua ++ ued) ++ y).drop ((x ++ (ua ++ ued) ++ y).length - d) =
          (ued ++ y).drop ((ued ++ y).length - d) := by
        have hlen_sub : (x ++ ua).length + (ued ++ y).length - d =
            (x ++ ua).length + ((ued ++ y).length - d) := by
          simp only [List.length_append]; omega
        rw [show x ++ (ua ++ ued) ++ y = (x ++ ua) ++ (ued ++ y) by simp [List.append_assoc],
          List.length_append, hlen_sub, drop_add_eq, List.drop_left]
      have h2 : (x ++ ued ++ y).drop ((x ++ ued ++ y).length - d) =
          (ued ++ y).drop ((ued ++ y).length - d) := by
        have hlen_sub : x.length + (ued ++ y).length - d =
            x.length + ((ued ++ y).length - d) := by
          simp only [List.length_append]; omega
        rw [List.append_assoc, List.length_append, hlen_sub, drop_add_eq, List.drop_left]
      rw [h1, h2]
    classical
    let _ : Fintype (SyntacticSemigroup K) := Fintype.ofFinite (SyntacticSemigroup K)
    let p := Fintype.card (SyntacticSemigroup K) - 1
    have hp : p + 1 = Fintype.card (SyntacticSemigroup K) := Nat.sub_add_cancel Fintype.card_pos
    let eS : FinCarrier (p + 1) ≃ SyntacticSemigroup K :=
      ((FinCarrier.equivFin (p + 1)).trans (finCongr hp)).trans
        (Fintype.equivFin (SyntacticSemigroup K)).symm
    let instP : Semigroup (FinCarrier (p + 1)) := eS.semigroup
    let _ : Semigroup (FinCarrier (p + 1)) := instP
    let heqS : FinCarrier (p + 1) ≃* SyntacticSemigroup K :=
      { eS with map_mul' := fun _ _ ↦ eS.apply_symm_apply _ }
    have hmemP : W_def.memFin p instP := fun a e he ↦ by
      apply heqS.injective
      rw [map_mul]
      exact hSK (heqS a) (heqS e) (by change heqS e * heqS e = heqS e; rw [← map_mul, he])
    exact ⟨p, instP, hmemP, SemigroupDivides.of_mulEquiv heqS.symm⟩
  have hLZ_def : W_def.Contains LeftZeroBool := by
    rcases hWLZ with ⟨n, inst, hmem, hdiv⟩
    exact ⟨n, inst, hle_def hmem, hdiv⟩
  rcases hLZ_def with ⟨n, inst, hmem, ⟨U, g, hg⟩⟩
  let _ : Semigroup (FinCarrier (n + 1)) := inst
  obtain ⟨u0, hu0⟩ := hg ⟨false⟩
  obtain ⟨u1, hu1⟩ := hg ⟨true⟩
  let ω := Semigroup.idempotentPower U
  let e1 := Semigroup.powSucc u1 (ω - 1)
  have he1 : IsIdempotentElem e1.1 :=
    congrArg Subtype.val (Semigroup.isIdempotentElem_powSucc_idempotentPower U u1)
  have hge1 : g e1 = ⟨true⟩ := by
    dsimp [e1]
    rw [Semigroup.map_powSucc, hu1]
    have htrue_idem : IsIdempotentElem (⟨true⟩ : LeftZeroBool) := rfl
    exact Semigroup.powSucc_eq_self_of_isIdempotentElem htrue_idem (ω - 1)
  have hUeq : u0 * e1 = e1 := Subtype.ext (hmem u0.1 e1.1 he1)
  have hbad : (⟨false⟩ : LeftZeroBool) = ⟨true⟩ := by
    calc
      (⟨false⟩ : LeftZeroBool) = (⟨false⟩ : LeftZeroBool) * ⟨true⟩ := rfl
      _ = g u0 * g e1 := by rw [hu0, hge1]
      _ = g (u0 * e1) := (map_mul g u0 e1).symm
      _ = g e1 := by rw [hUeq]
      _ = ⟨true⟩ := hge1
  cases hbad

/-! ### 2. Two-Sided `nop`-Padded Semigroup Programs and Closure of `P(V * D)` -/

theorem cons_head_tail_eq {γ : Type*} (l : List γ) (hl : l ≠ []) :
    l.head hl :: l.tail = l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons _ _ => rfl

theorem list_map_drop {γ δ : Type*} (f : γ → δ) :
    ∀ (n : ℕ) (l : List γ), (l.drop n).map f = (l.map f).drop n
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: xs => list_map_drop f n xs

theorem list_map_take {γ δ : Type*} (f : γ → δ) :
    ∀ (n : ℕ) (l : List γ), (l.take n).map f = (l.map f).take n
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: xs => congrArg (f x :: ·) (list_map_take f n xs)

/-- Underlying non-empty instruction list `P.head :: P.tail` of a semigroup program `P`. -/
@[expose]
def semProgToList {ι α S : Type*} (P : SemigroupProgram ι α S) : List (Instruction ι α S) :=
  P.head :: P.tail

theorem semProgToList_length {ι α S : Type*} (P : SemigroupProgram ι α S) :
    (semProgToList P).length = P.length :=
  P.length_toList

theorem semProg_eval_eq_evalMorph {ι α S : Type*} [Semigroup S]
    (P : SemigroupProgram ι α S) (x : ι → α) :
    SemigroupWithOne.evalMorph S (FreeMonoid.ofList ((semProgToList P).map (fun I ↦ I.eval x))) =
      SemigroupWithOne.coeHom S (P.eval x) :=
  P.evalMorph_toList x

theorem evalMorph_monoid_eq_coeHom_prod {M : Type*} [Monoid M] (z : List M) :
    SemigroupWithOne.evalMorph M (FreeMonoid.ofList z) = SemigroupWithOne.coeHom M z.prod := by
  induction z with
  | nil =>
    simp only [FreeMonoid.ofList_nil, map_one, List.prod_nil]
    exact ((SemigroupWithOne.mulEquivSelf M).map_one).symm
  | cons a z ih =>
    have h1 : FreeMonoid.ofList (a :: z) = FreeMonoid.of a * FreeMonoid.ofList z := rfl
    rw [h1, map_mul, SemigroupWithOne.evalMorph_of, ih, ← map_mul, List.prod_cons]

private def stripDollar {β : Type*} : β ⊕ Unit → Option β
  | .inl a => some a
  | .inr () => none

private def stripDollarBounded {β : Type*} {k : ℕ} (b : BoundedWord (β ⊕ Unit) k) :
    BoundedWord β k :=
  ⟨b.1.filterMap stripDollar, (List.length_filterMap_le _ _).trans b.2⟩

private lemma delayWreath_two_sided_nop {V : MonoidVariety} {M₀ : Type} [Monoid M₀] [Finite M₀]
    (hVM₀ : V.Contains M₀) {z₀ : M₀} (hz₀ : z₀ ≠ 1) {α S : Type} [Finite α]
    [Finite S] {K : _root_.Language S} (hK : DelayWreathLang S V K) :
    ∃ (T : Type) (_ : Semigroup T) (_ : Nonempty T) (_ : Finite T) (nop : T) (c : ℕ),
      (delaySemigroupVariety V).Contains T ∧ 0 < c ∧
      ∀ (n : ℕ) (_hn : 0 < n) (P : SemigroupProgram (Fin n) α S),
        ∃ (P' : SemigroupProgram (Fin n) α T) (F' : Set T),
          P'.length ≤ c * P.length ∧
          ∀ (a b : ℕ) (x : Fin n → α),
            ((semProgToList P).map (fun I ↦ I.eval x) ∈ K ↔
              SemigroupWithOne.evalMorph T (FreeMonoid.ofList
                (List.replicate a nop ++ (semProgToList P').map (fun I ↦ I.eval x) ++
                  List.replicate b nop)) ∈ SemigroupWithOne.coeHom T '' F') := by
  classical
  let W := delaySemigroupVariety V
  induction hK with
  | of_last_letters k S₀ =>
    let EncM := α → M₀
    have hVEnc : V.Contains EncM := V.contains_pi fun _ ↦ hVM₀
    let T := Fin k → EncM
    have hVT : V.Contains T := V.contains_pi fun _ ↦ hVEnc
    have hWT : W.Contains T := delaySemigroupVariety_contains_of_monoid hVT
    let encLetter : α → EncM := fun a₁ a₂ ↦ if a₁ = a₂ then z₀ else 1
    have henc_inj : Function.Injective encLetter := fun a₁ a₂ hEq ↦ by
      by_contra hne
      have h1 : encLetter a₁ a₁ = z₀ := by simp [encLetter]
      have h2 : encLetter a₂ a₁ = 1 := by simp [encLetter, Ne.symm hne]
      exact hz₀ (h1.symm.trans ((congrFun hEq a₁).trans h2))
    refine ⟨T, inferInstance, ⟨1⟩, inferInstance, (1 : T), 1, hWT, Nat.one_pos,
      fun n hn P ↦ ?_⟩
    let pList := semProgToList P
    let l := pList.length
    have hl_pos : 0 < l := by dsimp [l, pList, semProgToList]; omega
    let m := min k l
    let mkInst : Fin l → Instruction (Fin n) α T := fun j ↦
      if hj : l - m ≤ j.val then
        let r : Fin k := ⟨j.val - (l - m), by omega⟩
        ⟨(pList[j.val]'j.isLt).var, fun a r' ↦ if r' = r then encLetter a else 1⟩
      else
        ⟨⟨0, hn⟩, fun _ ↦ 1⟩
    let allInst := List.ofFn mkInst
    have hall_ne : allInst ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      dsimp [allInst] at this
      rw [List.length_ofFn] at this
      omega
    let P' : SemigroupProgram (Fin n) α T := ⟨allInst.head hall_ne, allInst.tail⟩
    have hP'list : semProgToList P' = allInst := cons_head_tail_eq allInst hall_ne
    have hP'len : P'.length ≤ 1 * P.length := by
      have := congrArg List.length hP'list
      simp only [semProgToList_length, allInst, List.length_ofFn, Nat.one_mul] at this ⊢
      exact le_of_eq (this.trans (semProgToList_length P))
    let F' : Set T := {t_val | ∃ x : Fin n → α,
      lastLetters k (pList.map (fun I ↦ I.eval x)) ∈ S₀ ∧
      ∀ (r : Fin m),
        t_val ⟨r.val, lt_of_lt_of_le r.isLt (Nat.min_le_left k l)⟩ =
          encLetter (x (pList[l - m + r.val]'(by omega)).var)}
    refine ⟨P', F', hP'len, fun a b x ↦ ?_⟩
    have hrep_one : ∀ r : ℕ, (List.replicate r (1 : T)).prod = 1 := fun r ↦
      List.prod_eq_one fun _ hy ↦ List.eq_of_mem_replicate hy
    have hev_prod : SemigroupWithOne.evalMorph T (FreeMonoid.ofList
        (List.replicate a (1 : T) ++ (semProgToList P').map (fun I ↦ I.eval x) ++
          List.replicate b (1 : T))) =
        SemigroupWithOne.coeHom T
          ((allInst.map (fun I : Instruction (Fin n) α T ↦ I.eval x)).prod) := by
      rw [evalMorph_monoid_eq_coeHom_prod, hP'list, List.prod_append, List.prod_append,
        hrep_one a, hrep_one b, one_mul, mul_one]
    have hcoord : ∀ (r : Fin m),
        ((allInst.map (fun I : Instruction (Fin n) α T ↦ I.eval x)).prod)
          ⟨r.val, lt_of_lt_of_le r.isLt (Nat.min_le_left k l)⟩ =
          encLetter (x (pList[l - m + r.val]'(by omega)).var) := fun r ↦ by
      let r₀ : Fin k := ⟨r.val, lt_of_lt_of_le r.isLt (Nat.min_le_left k l)⟩
      have happly_prod : ∀ (u : List T), u.prod r₀ = (u.map (fun f ↦ f r₀)).prod := by
        intro u; induction u with
        | nil => rfl
        | cons f u ihu => rw [List.prod_cons, Pi.mul_apply, ihu, List.map_cons, List.prod_cons]
      rw [happly_prod, List.map_map]
      let fn_r : Fin l → EncM := fun j ↦
        if l - m ≤ j.val then
          if r₀.val = j.val - (l - m) then encLetter (x (pList[j.val]'j.isLt).var) else 1
        else 1
      have hmap_eq : allInst.map ((fun f : T ↦ f r₀) ∘ fun I ↦ I.eval x) = List.ofFn fn_r := by
        dsimp [allInst]
        rw [List.map_ofFn]
        congr 1; funext j
        dsimp only [Function.comp_def, mkInst, fn_r, Instruction.eval]
        by_cases h1 : l - m ≤ j.val
        · simp only [h1, ↓reduceDIte, ↓reduceIte]
          by_cases h2 : r₀.val = j.val - (l - m)
          · have hfin : r₀ = ⟨j.val - (l - m), by omega⟩ := Fin.ext h2
            simp only [hfin, ↓reduceIte]
          · have hfin : r₀ ≠ ⟨j.val - (l - m), by omega⟩ := fun h ↦ h2 (congrArg Fin.val h)
            simp only [hfin, h2, ↓reduceIte]
        · simp only [h1, ↓reduceDIte, ↓reduceIte]
          rfl
      rw [hmap_eq]
      let idx : Fin l := ⟨l - m + r.val, by omega⟩
      have h1 : ∀ (q : ℕ) (f : Fin q → EncM) (i₀ : Fin q),
          (∀ j : Fin q, j ≠ i₀ → f j = 1) → (List.ofFn f).prod = f i₀ := by
        intro q; induction q with
        | zero => intro _ i₀; exact Fin.elim0 i₀
        | succ q ihq =>
          intro f i₀ hother
          rw [List.ofFn_succ, List.prod_cons]
          rcases Fin.eq_zero_or_eq_succ i₀ with rfl | ⟨i₀', rfl⟩
          · rw [List.prod_eq_one (fun y hy ↦ by
                rw [List.mem_ofFn] at hy; rcases hy with ⟨j, rfl⟩
                exact hother j.succ (Fin.succ_ne_zero j)),
              mul_one]
          · rw [hother 0 (Fin.succ_ne_zero i₀').symm, one_mul]
            exact ihq (fun j ↦ f j.succ) i₀'
              (fun j hj ↦ hother j.succ (fun h ↦ hj (Fin.succ_inj.mp h)))
      rw [h1 l fn_r idx (fun j hj ↦ by
        dsimp [fn_r, r₀]
        split_ifs with hge heq
        · exfalso; apply hj; ext; dsimp [idx]; omega
        · rfl
        · rfl)]
      have hge0 : l - m ≤ idx.val := Nat.le_add_right _ _
      have heq0 : r₀.val = idx.val - (l - m) := by dsimp [idx, r₀]; omega
      dsimp only [fn_r]
      simp only [hge0, ↓reduceIte]
      simp only [heq0, ↓reduceIte]
      rfl
    change lastLetters k (pList.map (fun I ↦ I.eval x)) ∈ S₀ ↔ _
    rw [hev_prod]
    simp only [Set.mem_image, SemigroupWithOne.coeHom_injective.eq_iff, exists_eq_right]
    refine ⟨fun hS ↦ ⟨x, hS, hcoord⟩, ?_⟩
    rintro ⟨y, hyS, hy_eq⟩
    have hlast_eq : lastLetters k (pList.map (fun I ↦ I.eval x)) =
        lastLetters k (pList.map (fun I ↦ I.eval y)) := by
      apply Subtype.ext
      dsimp only [val_lastLetters]
      rw [List.length_map, List.length_map, ← list_map_drop, ← list_map_drop]
      have hlen_sub : pList.length - k = l - m := by dsimp [l, m]; omega
      change (pList.drop (pList.length - k)).map (fun I ↦ I.eval x) =
        (pList.drop (pList.length - k)).map (fun I ↦ I.eval y)
      rw [hlen_sub]
      apply List.ext_getElem
      · simp
      · intro r hr₁ _
        simp only [List.getElem_map, List.getElem_drop]
        have hrm : r < m := by rw [List.length_map, List.length_drop] at hr₁; omega
        have hxy : encLetter (x (pList[l - m + r]'(by omega)).var) =
            encLetter (y (pList[l - m + r]'(by omega)).var) :=
          (hcoord ⟨r, hrm⟩).symm.trans (hy_eq ⟨r, hrm⟩)
        dsimp [Instruction.eval]
        rw [henc_inj hxy]
    rwa [hlast_eq]
  | @of_tagged k L' hreg hV =>
    let N := L'.SyntacticMonoid
    have _ : Finite N := (_root_.Language.IsRegular.iff_finite_syntacticMonoid L').mp hreg
    let fN := L'.homSyntacticMonoid
    let FN : Set N := (fN ∘ FreeMonoid.ofList) '' L'
    have hrecN : ∀ u, u ∈ L' ↔ fN (FreeMonoid.ofList u) ∈ FN := fun u ↦ by
      refine ⟨fun hu ↦ ⟨u, hu, rfl⟩, ?_⟩
      rintro ⟨y, hy, heq⟩
      have hmy := (_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp heq) [] []
      simp only [List.nil_append, List.append_nil] at hmy
      exact hmy.mp hy
    let gN : FreeMonoid ((S ⊕ Unit) × BoundedWord (S ⊕ Unit) k) →* N :=
      FreeMonoid.lift fun xp ↦ match xp.1 with
        | .inl s => fN (FreeMonoid.of (s, stripDollarBounded xp.2))
        | .inr () => 1
    let Lpad' : _root_.Language ((S ⊕ Unit) × BoundedWord (S ⊕ Unit) k) :=
      (gN ∘ FreeMonoid.ofList) ⁻¹' FN
    have hLpad_reg : Lpad'.IsRegular := _root_.Language.IsRegular.of_finite_monoid gN FN
    have hLpad_V : V.Contains Lpad'.SyntacticMonoid :=
      V.contains_of_divides hV
        (PaperLib.Language.syntacticMonoid_divides_of_recognizes gN FN rfl)
    let Kpad : _root_.Language (S ⊕ Unit) := {Z | tagPrev k Z ∈ Lpad'}
    have hKpad_delay : DelayWreathLang (S ⊕ Unit) V Kpad := .of_tagged k hLpad_reg hLpad_V
    have hKpad_reg : Kpad.IsRegular := delayWreathLang_isRegular hKpad_delay
    have _ : Finite Kpad.SyntacticMonoid :=
      (_root_.Language.IsRegular.iff_finite_syntacticMonoid Kpad).mp hKpad_reg
    let T := SyntacticSemigroup Kpad
    have hWT : W.Contains T := delaySemigroupVariety_contains_of_delayWreath hKpad_delay
    let stepT : (S ⊕ Unit) → T := fun u ↦
      ⟨Kpad.homSyntacticMonoid (FreeMonoid.ofList [u]), [u], List.cons_ne_nil _ _, rfl⟩
    let nop : T := stepT (Sum.inr ())
    let FKpad : Set Kpad.SyntacticMonoid := (Kpad.homSyntacticMonoid ∘ FreeMonoid.ofList) '' Kpad
    let F' : Set T := {t | t.1 ∈ FKpad}
    refine ⟨T, inferInstance, inferInstance, inferInstance, nop, 1, hWT, Nat.one_pos,
      fun n _ P ↦ ?_⟩
    let mapInst : Instruction (Fin n) α S → Instruction (Fin n) α T :=
      fun I ↦ ⟨I.var, fun a ↦ stepT (Sum.inl (I.select a))⟩
    let P' : SemigroupProgram (Fin n) α T := ⟨mapInst P.head, P.tail.map mapInst⟩
    have hP'len : P'.length ≤ 1 * P.length := by
      dsimp only [P']
      rcases P with ⟨_, _⟩
      simp
    refine ⟨P', F', hP'len, fun a b x ↦ ?_⟩
    let z : List S := (semProgToList P).map (fun I ↦ I.eval x)
    let Z : List (S ⊕ Unit) :=
      List.replicate a (Sum.inr () : S ⊕ Unit) ++ z.map Sum.inl ++
        List.replicate b (Sum.inr () : S ⊕ Unit)
    have hZ_ne : Z ≠ [] := by
      dsimp [Z, z, semProgToList]
      exact List.append_ne_nil_of_left_ne_nil
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) _
    have hmap_P' : List.replicate a nop ++ (semProgToList P').map (fun I ↦ I.eval x) ++
        List.replicate b nop = Z.map stepT := by
      have hp' : (semProgToList P').map (fun I ↦ I.eval x) = (z.map Sum.inl).map stepT := by
        dsimp [P', semProgToList, z, mapInst, Instruction.eval]
        simp [List.map_map, Function.comp_def]
      simp [Z, nop, hp', List.map_append, List.map_replicate]
    have hstepT_eval : ∀ {U : List (S ⊕ Unit)} (hU : U ≠ []),
        ∃ t : T, SemigroupWithOne.evalMorph T (FreeMonoid.ofList (U.map stepT)) =
          SemigroupWithOne.coeHom T t ∧ t.1 = Kpad.homSyntacticMonoid (FreeMonoid.ofList U) := by
      intro U; induction U with
      | nil => intro h; exact absurd rfl h
      | cons u rest ih =>
        intro _
        rcases rest with _ | ⟨v, rest'⟩
        · exact ⟨stepT u, SemigroupWithOne.evalMorph_of (stepT u), rfl⟩
        · obtain ⟨t', ht'1, ht'2⟩ := ih (List.cons_ne_nil v rest')
          refine ⟨stepT u * t', ?_, ?_⟩
          · simp only [List.map_cons] at ht'1 ⊢
            have h1 : FreeMonoid.ofList (stepT u :: stepT v :: List.map stepT rest') =
                FreeMonoid.of (stepT u) *
                  FreeMonoid.ofList (stepT v :: List.map stepT rest') := rfl
            rw [h1, map_mul, SemigroupWithOne.evalMorph_of, ht'1, ← map_mul]
          · change (stepT u).1 * t'.1 = _
            rw [ht'2, ← map_mul, ← FreeMonoid.ofList_append]; rfl
    obtain ⟨tZ, htZ1, htZ2⟩ := hstepT_eval hZ_ne
    have hgN_right : ∀ (W₀ : List (S ⊕ Unit)) (r : ℕ),
        gN (FreeMonoid.ofList (tagPrev k (W₀ ++ List.replicate r (Sum.inr () : S ⊕ Unit)))) =
          gN (FreeMonoid.ofList (tagPrev k W₀)) := by
      intro W₀ r; induction r with
      | zero => simp
      | succ r ihr =>
        rw [List.replicate_succ', ← List.append_assoc, tagPrev_append_singleton,
          FreeMonoid.ofList_append, map_mul, ihr,
          show FreeMonoid.ofList [((Sum.inr () : S ⊕ Unit),
              lastLetters k (W₀ ++ List.replicate r (Sum.inr () : S ⊕ Unit)))] =
            FreeMonoid.of ((Sum.inr () : S ⊕ Unit),
              lastLetters k (W₀ ++ List.replicate r (Sum.inr () : S ⊕ Unit))) from rfl,
          FreeMonoid.lift_eval_of, mul_one]
    have hgN_left : ∀ (z₀ : List S),
        gN (FreeMonoid.ofList
          (tagPrev k (List.replicate a (Sum.inr () : S ⊕ Unit) ++ z₀.map Sum.inl))) =
        fN (FreeMonoid.ofList (tagPrev k z₀)) := by
      intro z₀; induction z₀ using List.reverseRecOn with
      | nil =>
        simp only [List.map_nil, List.append_nil]
        simpa using hgN_right [] a
      | append_singleton z₀ s₀ ih =>
        rw [List.map_append, List.map_singleton, ← List.append_assoc,
          tagPrev_append_singleton, FreeMonoid.ofList_append, map_mul, ih,
          tagPrev_append_singleton, FreeMonoid.ofList_append, map_mul]
        congr 1
        have hfm_rep : ∀ t, List.filterMap (stripDollar (β := S))
            (List.replicate t (Sum.inr () : S ⊕ Unit)) = [] := by
          intro t; induction t with
          | zero => rfl
          | succ t iht =>
            rw [List.replicate_succ]
            dsimp only [List.filterMap, stripDollar]
            exact iht
        have hfm_map : ∀ u : List S, List.filterMap (stripDollar (β := S)) (u.map Sum.inl) = u := by
          intro u; induction u with
          | nil => rfl
          | cons c u ihu => simp [stripDollar, ihu]
        have hstrip : stripDollarBounded
            (lastLetters k (List.replicate a (Sum.inr () : S ⊕ Unit) ++ z₀.map Sum.inl)) =
            lastLetters k z₀ := by
          apply Subtype.ext
          dsimp [stripDollarBounded, val_lastLetters]
          have hlen_app : (List.replicate a (Sum.inr () : S ⊕ Unit) ++ z₀.map Sum.inl).length =
              a + z₀.length := by simp
          rcases le_or_gt z₀.length k with hle | hgt
          · rw [hlen_app, show a + z₀.length - k = a - (k - z₀.length) by omega,
              List.drop_append_of_le_length (by simp), List.drop_replicate,
              List.filterMap_append, hfm_rep, List.nil_append, hfm_map,
              show z₀.length - k = 0 by omega, List.drop_zero]
          · rw [hlen_app, show a + z₀.length - k = a + (z₀.length - k) by omega,
              drop_add_eq, List.drop_append_of_le_length (by simp), List.drop_replicate,
              Nat.sub_self, List.replicate_zero, List.nil_append, ← list_map_drop, hfm_map]
        change gN (FreeMonoid.of _) = fN (FreeMonoid.of _)
        rw [FreeMonoid.lift_eval_of, hstrip]
    have hrecKpad : Z ∈ Kpad ↔ tZ.1 ∈ FKpad := by
      rw [htZ2]
      refine ⟨fun hZ ↦ ⟨Z, hZ, rfl⟩, ?_⟩
      rintro ⟨Y, hY, heq⟩
      have hmy := (_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp heq) [] []
      simp only [List.nil_append, List.append_nil] at hmy
      exact hmy.mp hY
    rw [hmap_P', htZ1]
    simp only [Set.mem_image, SemigroupWithOne.coeHom_injective.eq_iff, exists_eq_right]
    change tagPrev k z ∈ L' ↔ tZ.1 ∈ FKpad
    rw [← hrecKpad]
    change tagPrev k z ∈ L' ↔ gN (FreeMonoid.ofList (tagPrev k Z)) ∈ FN
    rw [hrecN, hgN_right _ b, hgN_left z]
  | union _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨T₁, _, _, _, nop₁, c₁, hWT₁, hc₁, hP₁⟩
    rcases ih₂ with ⟨T₂, _, _, _, nop₂, c₂, hWT₂, _, hP₂⟩
    refine ⟨T₁ × T₂, inferInstance, inferInstance, inferInstance, (nop₁, nop₂), c₁ + c₂,
      W.contains_prod hWT₁ hWT₂, Nat.add_pos_left hc₁ c₂, fun n hn P ↦ ?_⟩
    obtain ⟨P₁', F₁', hlen₁, hiff₁⟩ := hP₁ n hn P
    obtain ⟨P₂', F₂', hlen₂, hiff₂⟩ := hP₂ n hn P
    let leftList : List (Instruction (Fin n) α (T₁ × T₂)) :=
      (semProgToList P₁').map fun I ↦ ⟨I.var, fun a ↦ (I.select a, nop₂)⟩
    let rightList : List (Instruction (Fin n) α (T₁ × T₂)) :=
      (semProgToList P₂').map fun I ↦ ⟨I.var, fun a ↦ (nop₁, I.select a)⟩
    let comb := leftList ++ rightList
    have hcomb_ne : comb ≠ [] :=
      List.append_ne_nil_of_left_ne_nil (by simp [leftList, semProgToList]) _
    let P' : SemigroupProgram (Fin n) α (T₁ × T₂) := ⟨comb.head hcomb_ne, comb.tail⟩
    have hP'list : semProgToList P' = comb := cons_head_tail_eq comb hcomb_ne
    have hP'len : P'.length ≤ (c₁ + c₂) * P.length := by
      rw [← semProgToList_length, hP'list]
      simp only [comb, leftList, rightList, List.length_append, List.length_map,
        semProgToList_length, Nat.add_mul]
      omega
    refine ⟨P', {p | p.1 ∈ F₁' ∨ p.2 ∈ F₂'}, hP'len, fun a b x ↦ ?_⟩
    let full := List.replicate a (nop₁, nop₂) ++ (semProgToList P').map (fun I ↦ I.eval x) ++
      List.replicate b (nop₁, nop₂)
    have hfull_ne : full ≠ [] := by
      dsimp [full]; rw [hP'list]
      exact List.append_ne_nil_of_left_ne_nil
        (List.append_ne_nil_of_right_ne_nil _ (mt List.map_eq_nil_iff.mp hcomb_ne)) _
    obtain ⟨p_res, hp_res⟩ := SemigroupWithOne.evalMorph_ne_nil hfull_ne
    have hfst_list : full.map (MulHom.fst T₁ T₂) =
        List.replicate a nop₁ ++ (semProgToList P₁').map (fun I ↦ I.eval x) ++
          List.replicate (P₂'.length + b) nop₁ := by
      dsimp [full]
      rw [hP'list]
      simp [comb, leftList, rightList, List.map_append, List.map_replicate, List.map_map,
        Function.comp_def, Instruction.eval, List.append_assoc, semProgToList_length]
    have hsnd_list : full.map (MulHom.snd T₁ T₂) =
        List.replicate (a + P₁'.length) nop₂ ++ (semProgToList P₂').map (fun I ↦ I.eval x) ++
          List.replicate b nop₂ := by
      dsimp [full]
      rw [hP'list]
      simp [comb, leftList, rightList, List.map_append, List.map_replicate, List.map_map,
        Function.comp_def, Instruction.eval, ← List.append_assoc, semProgToList_length]
    have hev₁ := evalMorph_map_hom (MulHom.fst T₁ T₂) hfull_ne p_res hp_res
    have hev₂ := evalMorph_map_hom (MulHom.snd T₁ T₂) hfull_ne p_res hp_res
    rw [hfst_list] at hev₁
    rw [hsnd_list] at hev₂
    change _ ∈ _ + _ ↔ SemigroupWithOne.evalMorph (T₁ × T₂) (FreeMonoid.ofList full) ∈ _
    rw [_root_.Language.mem_add, hiff₁ a (P₂'.length + b) x, hiff₂ (a + P₁'.length) b x,
      hev₁, hev₂, hp_res]
    simp [SemigroupWithOne.coeHom_injective.eq_iff]
  | inter _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨T₁, _, _, _, nop₁, c₁, hWT₁, hc₁, hP₁⟩
    rcases ih₂ with ⟨T₂, _, _, _, nop₂, c₂, hWT₂, _, hP₂⟩
    refine ⟨T₁ × T₂, inferInstance, inferInstance, inferInstance, (nop₁, nop₂), c₁ + c₂,
      W.contains_prod hWT₁ hWT₂, Nat.add_pos_left hc₁ c₂, fun n hn P ↦ ?_⟩
    obtain ⟨P₁', F₁', hlen₁, hiff₁⟩ := hP₁ n hn P
    obtain ⟨P₂', F₂', hlen₂, hiff₂⟩ := hP₂ n hn P
    let leftList : List (Instruction (Fin n) α (T₁ × T₂)) :=
      (semProgToList P₁').map fun I ↦ ⟨I.var, fun a ↦ (I.select a, nop₂)⟩
    let rightList : List (Instruction (Fin n) α (T₁ × T₂)) :=
      (semProgToList P₂').map fun I ↦ ⟨I.var, fun a ↦ (nop₁, I.select a)⟩
    let comb := leftList ++ rightList
    have hcomb_ne : comb ≠ [] :=
      List.append_ne_nil_of_left_ne_nil (by simp [leftList, semProgToList]) _
    let P' : SemigroupProgram (Fin n) α (T₁ × T₂) := ⟨comb.head hcomb_ne, comb.tail⟩
    have hP'list : semProgToList P' = comb := cons_head_tail_eq comb hcomb_ne
    have hP'len : P'.length ≤ (c₁ + c₂) * P.length := by
      rw [← semProgToList_length, hP'list]
      simp only [comb, leftList, rightList, List.length_append, List.length_map,
        semProgToList_length, Nat.add_mul]
      omega
    refine ⟨P', {p | p.1 ∈ F₁' ∧ p.2 ∈ F₂'}, hP'len, fun a b x ↦ ?_⟩
    let full := List.replicate a (nop₁, nop₂) ++ (semProgToList P').map (fun I ↦ I.eval x) ++
      List.replicate b (nop₁, nop₂)
    have hfull_ne : full ≠ [] := by
      dsimp [full]; rw [hP'list]
      exact List.append_ne_nil_of_left_ne_nil
        (List.append_ne_nil_of_right_ne_nil _ (mt List.map_eq_nil_iff.mp hcomb_ne)) _
    obtain ⟨p_res, hp_res⟩ := SemigroupWithOne.evalMorph_ne_nil hfull_ne
    have hfst_list : full.map (MulHom.fst T₁ T₂) =
        List.replicate a nop₁ ++ (semProgToList P₁').map (fun I ↦ I.eval x) ++
          List.replicate (P₂'.length + b) nop₁ := by
      dsimp [full]; rw [hP'list]
      simp [comb, leftList, rightList, List.map_append, List.map_replicate, List.map_map,
        Function.comp_def, Instruction.eval, List.append_assoc, semProgToList_length]
    have hsnd_list : full.map (MulHom.snd T₁ T₂) =
        List.replicate (a + P₁'.length) nop₂ ++ (semProgToList P₂').map (fun I ↦ I.eval x) ++
          List.replicate b nop₂ := by
      dsimp [full]; rw [hP'list]
      simp [comb, leftList, rightList, List.map_append, List.map_replicate, List.map_map,
        Function.comp_def, Instruction.eval, ← List.append_assoc, semProgToList_length]
    have hev₁ := evalMorph_map_hom (MulHom.fst T₁ T₂) hfull_ne p_res hp_res
    have hev₂ := evalMorph_map_hom (MulHom.snd T₁ T₂) hfull_ne p_res hp_res
    rw [hfst_list] at hev₁
    rw [hsnd_list] at hev₂
    refine (and_congr (hiff₁ a (P₂'.length + b) x) (hiff₂ (a + P₁'.length) b x)).trans ?_
    change _ ↔ SemigroupWithOne.evalMorph (T₁ × T₂) (FreeMonoid.ofList full) ∈ _
    rw [hev₁, hev₂, hp_res]
    simp [SemigroupWithOne.coeHom_injective.eq_iff]

private def HasNopProg (α : Type) (W : SemigroupVariety) (L : _root_.Language α) : Prop :=
  ∃ (T : Type) (_ : Semigroup T) (_ : Nonempty T) (_ : Finite T) (nop : T) (s : ℕ → ℕ),
    W.Contains T ∧ PolynomiallyBounded s ∧
    ∀ n : ℕ, 0 < n →
      ∃ (P : SemigroupProgram (Fin n) α T) (F : Set T),
        P.length ≤ s n ∧
        ∀ (a b : ℕ) (x : Fin n → α),
          L.slice n x = true ↔
            SemigroupWithOne.evalMorph T (FreeMonoid.ofList
              (List.replicate a nop ++ (semProgToList P).map (fun I ↦ I.eval x) ++
                List.replicate b nop)) ∈ SemigroupWithOne.coeHom T '' F

private lemma progSemigroup_of_hasNopProg {α : Type} {W : SemigroupVariety}
    {L : _root_.Language α} (h : HasNopProg α W L) : L ∈ ProgSemigroupVariety α W := by
  rcases h with ⟨T, _, _, _, nop, s, hWT, hs, hP⟩
  refine ⟨T, inferInstance, inferInstance, inferInstance, hWT, s, hs, fun n hn ↦ ?_⟩
  obtain ⟨P, F, hlen, hiff⟩ := hP n hn
  refine ⟨P, F, fun x ↦ ?_, hlen⟩
  have h0 := hiff 0 0 x
  simp only [List.replicate_zero, List.nil_append, List.append_nil,
    semProg_eval_eq_evalMorph P x, Set.mem_image, SemigroupWithOne.coeHom_injective.eq_iff,
    exists_eq_right] at h0
  exact h0

private lemma hasNopProg_of_progSemigroup {V : MonoidVariety} (hV : V ≠ MonoidVariety.trivial)
    {α : Type} [Finite α] {L : _root_.Language α}
    (hL : L ∈ ProgSemigroupVariety α (delaySemigroupVariety V)) :
    HasNopProg α (delaySemigroupVariety V) L := by
  classical
  let W := delaySemigroupVariety V
  rcases hL with ⟨S, _, _, _, hWS, s, hs_poly, hP⟩
  obtain ⟨M₀, _, _, hVM₀, z₀, hz₀⟩ := exists_ne_one_of_ne_trivial hV
  have hrecS := recognizesByDelay_of_contains hWS
  let Ftype := Set S
  let _ : Fintype Ftype := Fintype.ofFinite Ftype
  have hF_nop : ∀ F : Ftype,
      ∃ (T : Type) (_ : Semigroup T) (_ : Nonempty T) (_ : Finite T) (nop : T) (c : ℕ),
        W.Contains T ∧ 0 < c ∧
        ∀ (n : ℕ) (hn : 0 < n) (P : SemigroupProgram (Fin n) α S),
          ∃ (P' : SemigroupProgram (Fin n) α T) (F' : Set T),
            P'.length ≤ c * P.length ∧
            ∀ (a b : ℕ) (x : Fin n → α),
              (P.eval x ∈ F ↔
                SemigroupWithOne.evalMorph T (FreeMonoid.ofList
                  (List.replicate a nop ++ (semProgToList P').map (fun I ↦ I.eval x) ++
                    List.replicate b nop)) ∈ SemigroupWithOne.coeHom T '' F') := fun F ↦ by
    obtain ⟨T, iS, iN, iF, nop, c, hWT, hc, hsim⟩ :=
      delayWreath_two_sided_nop (α := α) hVM₀ hz₀ (hrecS S id F)
    refine ⟨T, iS, iN, iF, nop, c, hWT, hc, fun n hn P ↦ ?_⟩
    obtain ⟨P', F', hlen', hiff'⟩ := hsim n hn P
    refine ⟨P', F', hlen', fun a b x ↦ ?_⟩
    have h1 := hiff' a b x
    have hlhs : ((semProgToList P).map (fun I ↦ I.eval x) ∈
        {w : List S | w ≠ [] ∧
          SemigroupWithOne.evalMorph S (FreeMonoid.ofList (w.map id)) ∈
            SemigroupWithOne.coeHom S '' F}) ↔ P.eval x ∈ F := by
      change ((semProgToList P).map (fun I ↦ I.eval x) ≠ [] ∧
        SemigroupWithOne.evalMorph S
          (FreeMonoid.ofList (((semProgToList P).map (fun I ↦ I.eval x)).map id)) ∈
          SemigroupWithOne.coeHom S '' F) ↔ P.eval x ∈ F
      rw [List.map_id, semProg_eval_eq_evalMorph P x]
      have hne : (semProgToList P).map (fun I ↦ I.eval x) ≠ [] := by
        dsimp [semProgToList]; exact List.cons_ne_nil _ _
      simp only [Set.mem_image, SemigroupWithOne.coeHom_injective.eq_iff, exists_eq_right]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hne, h⟩⟩
    exact hlhs.symm.trans h1
  let TF : Ftype → Type := fun F ↦ Classical.choose (hF_nop F)
  let instSF : ∀ F, Semigroup (TF F) := fun F ↦ Classical.choose (Classical.choose_spec (hF_nop F))
  let _ : ∀ F, Semigroup (TF F) := instSF
  let instNF : ∀ F, Nonempty (TF F) := fun F ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hF_nop F)))
  let _ : ∀ F, Nonempty (TF F) := instNF
  let instFF : ∀ F, Finite (TF F) := fun F ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (hF_nop F))))
  let _ : ∀ F, Finite (TF F) := instFF
  let nopF : ∀ F, TF F := fun F ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (hF_nop F)))))
  let cF : Ftype → ℕ := fun F ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hF_nop F))))))
  have hspecF : ∀ F : Ftype, W.Contains (TF F) ∧ 0 < cF F ∧
      ∀ (n : ℕ) (hn : 0 < n) (P : SemigroupProgram (Fin n) α S),
        ∃ (P' : SemigroupProgram (Fin n) α (TF F)) (F' : Set (TF F)),
          P'.length ≤ cF F * P.length ∧
          ∀ (a b : ℕ) (x : Fin n → α),
            (P.eval x ∈ F ↔
              SemigroupWithOne.evalMorph (TF F) (FreeMonoid.ofList
                (List.replicate a (nopF F) ++ (semProgToList P').map (fun I ↦ I.eval x) ++
                  List.replicate b (nopF F))) ∈ SemigroupWithOne.coeHom (TF F) '' F') :=
    fun F ↦ Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hF_nop F))))))
  let BigT := ∀ F : Ftype, TF F
  let bigNop : BigT := fun F ↦ nopF F
  let C_max : ℕ := Finset.univ.sup cF + 1
  rcases polynomiallyBounded_iff_le.mp hs_poly with ⟨c_p, d_p, hk_p⟩
  refine ⟨BigT, inferInstance, inferInstance, inferInstance, bigNop, fun n ↦ C_max * s n,
    semigroupVariety_contains_pi W (fun F ↦ (hspecF F).1),
    polynomiallyBounded_iff_le.mpr ⟨C_max * c_p, d_p, fun n ↦ by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left C_max (hk_p n)⟩,
    fun n hn ↦ ?_⟩
  obtain ⟨P, F, hPF, hPlen⟩ := hP n hn
  obtain ⟨P_F, F_F, hlen_F, hiff_F⟩ := (hspecF F).2.2 n hn P
  let liftInst : Instruction (Fin n) α (TF F) → Instruction (Fin n) α BigT :=
    fun I ↦ ⟨I.var, fun a G ↦ if h : G = F then h ▸ I.select a else nopF G⟩
  let P_big : SemigroupProgram (Fin n) α BigT := ⟨liftInst P_F.head, P_F.tail.map liftInst⟩
  have hPbig_len : P_big.length ≤ C_max * s n := by
    have hPF_eq : P_big.length = P_F.length := by
      dsimp only [P_big]
      rcases P_F with ⟨_, _⟩
      simp
    have hc_le : cF F ≤ C_max := le_trans (Finset.le_sup (Finset.mem_univ F)) (Nat.le_succ _)
    calc
      P_big.length = P_F.length := hPF_eq
      _ ≤ cF F * P.length := hlen_F
      _ ≤ C_max * s n := Nat.mul_le_mul hc_le hPlen
  refine ⟨P_big, {g | g F ∈ F_F}, hPbig_len, fun a b x ↦ ?_⟩
  let projF : BigT →ₙ* TF F :=
    { toFun := fun g ↦ g F, map_mul' := fun _ _ ↦ rfl }
  let fullBig := List.replicate a bigNop ++ (semProgToList P_big).map (fun I ↦ I.eval x) ++
    List.replicate b bigNop
  have hfull_ne : fullBig ≠ [] :=
    List.append_ne_nil_of_left_ne_nil
      (List.append_ne_nil_of_right_ne_nil _ (by simp [semProgToList])) _
  obtain ⟨g_res, hg_res⟩ := SemigroupWithOne.evalMorph_ne_nil hfull_ne
  have hmap_proj : fullBig.map projF =
      List.replicate a (nopF F) ++ (semProgToList P_F).map (fun I ↦ I.eval x) ++
        List.replicate b (nopF F) := by
    dsimp [fullBig, P_big, semProgToList, liftInst, projF, bigNop]
    simp [List.map_append, List.map_replicate, List.map_map, Function.comp_def, Instruction.eval]
  have hev := evalMorph_map_hom projF hfull_ne g_res hg_res
  rw [hmap_proj] at hev
  rw [hPF x, hiff_F a b x, hev, hg_res]
  simp [projF, SemigroupWithOne.coeHom_injective.eq_iff]

theorem progSemigroup_closure {V : MonoidVariety}
    (hV : V ≠ MonoidVariety.trivial) :
    let W := delaySemigroupVariety V
    (∀ α : Type, [Finite α] → (0 : _root_.Language α) ∈ ProgSemigroupVariety α W) ∧
    (∀ (α : Type) [Finite α] {L : _root_.Language α},
      L ∈ ProgSemigroupVariety α W → Lᶜ ∈ ProgSemigroupVariety α W) ∧
    (∀ (α : Type) [Finite α] {L₁ L₂ : _root_.Language α},
      L₁ ∈ ProgSemigroupVariety α W → L₂ ∈ ProgSemigroupVariety α W →
        L₁ + L₂ ∈ ProgSemigroupVariety α W) ∧
    (∀ (α : Type) [Finite α] {L₁ L₂ : _root_.Language α},
      L₁ ∈ ProgSemigroupVariety α W → L₂ ∈ ProgSemigroupVariety α W →
        L₁ ⊓ L₂ ∈ ProgSemigroupVariety α W) ∧
    (∀ (α : Type) [Finite α] (u v : List α) {L : _root_.Language α},
      L ∈ ProgSemigroupVariety α W →
        PaperLib.Language.twoSidedQuotient u v L ∈ ProgSemigroupVariety α W) ∧
    (∀ (α β : Type) [Finite α] [Finite β] {k : ℕ}, 0 < k →
      ∀ {μ : _root_.Language.Hom α β}, (∀ a : α, (μ [a]).length = k) →
        ∀ {L : _root_.Language β}, L ∈ ProgSemigroupVariety β W →
          L.preimage μ ∈ ProgSemigroupVariety α W) := by
  dsimp only
  let W := delaySemigroupVariety V
  have hpoly_lin : ∀ {f : ℕ → ℕ}, PolynomiallyBounded f → ∀ k b : ℕ,
      PolynomiallyBounded (fun n ↦ f (k * n + b)) := by
    intro f hf k b
    rw [polynomiallyBounded_iff_le] at hf ⊢
    rcases hf with ⟨c, d, hf⟩
    refine ⟨c * (max k 1 + b + 1) ^ d, d, fun n ↦ ?_⟩
    have hlin : k * n + b + 1 ≤ (max k 1 + b + 1) * (n + 1) := by
      have hk : k * n ≤ max k 1 * n := Nat.mul_le_mul_right n (Nat.le_max_left k 1)
      calc
        k * n + b + 1 ≤ max k 1 * n + (b + 1) * 1 := by omega
        _ ≤ max k 1 * (n + 1) + (b + 1) * (n + 1) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_succ n))
            (Nat.mul_le_mul_left _ (Nat.succ_pos n))
        _ = (max k 1 + b + 1) * (n + 1) := by rw [← Nat.add_mul, Nat.add_assoc]
    calc
      f (k * n + b) ≤ c * (k * n + b + 1) ^ d := hf _
      _ ≤ c * ((max k 1 + b + 1) * (n + 1)) ^ d :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlin d)
      _ = c * (max k 1 + b + 1) ^ d * (n + 1) ^ d := by rw [Nat.mul_pow, Nat.mul_assoc]
  have hzero : ∀ (α : Type) [Finite α], (0 : _root_.Language α) ∈ ProgSemigroupVariety α W :=
    fun α _ ↦ by
      refine ⟨RightZeroBool, inferInstance, inferInstance, inferInstance,
        contains_rightZeroBool_delay V, fun _ ↦ 1,
        polynomiallyBounded_iff_le.mpr ⟨1, 0, fun _ ↦ by simp⟩, fun n hn ↦ ?_⟩
      refine ⟨⟨⟨⟨0, hn⟩, fun _ ↦ ⟨false⟩⟩, []⟩, ∅, fun x ↦ ?_, le_rfl⟩
      rw [Language.slice_eq_true_iff]; simp
  have hcompl : ∀ (α : Type) [Finite α] {L : _root_.Language α},
      L ∈ ProgSemigroupVariety α W → Lᶜ ∈ ProgSemigroupVariety α W :=
    fun α _ _ ⟨S, _, _, _, hWS, s, hs, hP⟩ ↦
      ⟨S, inferInstance, inferInstance, inferInstance, hWS, s, hs, fun n hn ↦ by
        obtain ⟨P, F, hPF, hlen⟩ := hP n hn
        refine ⟨P, Fᶜ, fun x ↦ ?_, hlen⟩
        rw [Language.slice_compl, Bool.not_eq_true', ← Bool.not_eq_true, hPF x,
          Set.mem_compl_iff]⟩
  have hadd : ∀ (α : Type) [Finite α] {L₁ L₂ : _root_.Language α},
      L₁ ∈ ProgSemigroupVariety α W → L₂ ∈ ProgSemigroupVariety α W →
        L₁ + L₂ ∈ ProgSemigroupVariety α W := fun α _ L₁ L₂ h₁ h₂ ↦ by
    rcases hasNopProg_of_progSemigroup hV h₁ with ⟨T₁, _, _, _, nop₁, s₁, hWT₁, hs₁, hP₁⟩
    rcases hasNopProg_of_progSemigroup hV h₂ with ⟨T₂, _, _, _, nop₂, s₂, hWT₂, hs₂, hP₂⟩
    apply progSemigroup_of_hasNopProg
    rcases polynomiallyBounded_iff_le.mp hs₁ with ⟨c₁, d₁, hk₁⟩
    rcases polynomiallyBounded_iff_le.mp hs₂ with ⟨c₂, d₂, hk₂⟩
    refine ⟨T₁ × T₂, inferInstance, inferInstance, inferInstance, (nop₁, nop₂),
      fun n ↦ s₁ n + s₂ n, W.contains_prod hWT₁ hWT₂,
      polynomiallyBounded_iff_le.mpr ⟨c₁ + c₂, max d₁ d₂, fun n ↦ by
        have h1 : (n + 1) ^ d₁ ≤ (n + 1) ^ max d₁ d₂ :=
          Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left d₁ d₂)
        have h2 : (n + 1) ^ d₂ ≤ (n + 1) ^ max d₁ d₂ :=
          Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right d₁ d₂)
        calc
          s₁ n + s₂ n ≤ c₁ * (n + 1) ^ d₁ + c₂ * (n + 1) ^ d₂ := Nat.add_le_add (hk₁ n) (hk₂ n)
          _ ≤ c₁ * (n + 1) ^ max d₁ d₂ + c₂ * (n + 1) ^ max d₁ d₂ :=
            Nat.add_le_add (Nat.mul_le_mul_left c₁ h1) (Nat.mul_le_mul_left c₂ h2)
          _ = (c₁ + c₂) * (n + 1) ^ max d₁ d₂ := (Nat.add_mul c₁ c₂ _).symm⟩,
      fun n hn ↦ ?_⟩
    obtain ⟨P₁, F₁, hlen₁, hiff₁⟩ := hP₁ n hn
    obtain ⟨P₂, F₂, hlen₂, hiff₂⟩ := hP₂ n hn
    let leftL := (semProgToList P₁).map fun I ↦
      (⟨I.var, fun a ↦ (I.select a, nop₂)⟩ : Instruction (Fin n) α (T₁ × T₂))
    let rightL := (semProgToList P₂).map fun I ↦
      (⟨I.var, fun a ↦ (nop₁, I.select a)⟩ : Instruction (Fin n) α (T₁ × T₂))
    let comb := leftL ++ rightL
    have hcomb_ne : comb ≠ [] :=
      List.append_ne_nil_of_left_ne_nil (by simp [leftL, semProgToList]) _
    let P' : SemigroupProgram (Fin n) α (T₁ × T₂) := ⟨comb.head hcomb_ne, comb.tail⟩
    have hP'list : semProgToList P' = comb := cons_head_tail_eq comb hcomb_ne
    have hP'len : P'.length ≤ s₁ n + s₂ n := by
      rw [← semProgToList_length, hP'list]
      simp only [comb, leftL, rightL, List.length_append, List.length_map, semProgToList_length]
      omega
    refine ⟨P', {p | p.1 ∈ F₁ ∨ p.2 ∈ F₂}, hP'len, fun a b x ↦ ?_⟩
    let full := List.replicate a (nop₁, nop₂) ++ (semProgToList P').map (fun I ↦ I.eval x) ++
      List.replicate b (nop₁, nop₂)
    have hfull_ne : full ≠ [] := by
      dsimp [full]; rw [hP'list]
      exact List.append_ne_nil_of_left_ne_nil
        (List.append_ne_nil_of_right_ne_nil _ (mt List.map_eq_nil_iff.mp hcomb_ne)) _
    obtain ⟨p_res, hp_res⟩ := SemigroupWithOne.evalMorph_ne_nil hfull_ne
    have hev₁ := evalMorph_map_hom (MulHom.fst T₁ T₂) hfull_ne p_res hp_res
    have hev₂ := evalMorph_map_hom (MulHom.snd T₁ T₂) hfull_ne p_res hp_res
    have hfst_eq : full.map (MulHom.fst T₁ T₂) =
        List.replicate a nop₁ ++ (semProgToList P₁).map (fun I ↦ I.eval x) ++
          List.replicate (P₂.length + b) nop₁ := by
      dsimp [full]; rw [hP'list]
      simp [comb, leftL, rightL, List.map_append, List.map_replicate, List.map_map,
        Function.comp_def, Instruction.eval, List.append_assoc, semProgToList_length]
    have hsnd_eq : full.map (MulHom.snd T₁ T₂) =
        List.replicate (a + P₁.length) nop₂ ++ (semProgToList P₂).map (fun I ↦ I.eval x) ++
          List.replicate b nop₂ := by
      dsimp [full]; rw [hP'list]
      simp [comb, leftL, rightL, List.map_append, List.map_replicate, List.map_map,
        Function.comp_def, Instruction.eval, ← List.append_assoc, semProgToList_length]
    rw [hfst_eq] at hev₁
    rw [hsnd_eq] at hev₂
    rw [Language.slice_eq_true_iff, _root_.Language.mem_add, ← Language.slice_eq_true_iff,
      ← Language.slice_eq_true_iff, hiff₁ a (P₂.length + b) x, hiff₂ (a + P₁.length) b x,
      hev₁, hev₂]
    change _ ↔ SemigroupWithOne.evalMorph (T₁ × T₂) (FreeMonoid.ofList full) ∈ _
    rw [hp_res]
    simp [SemigroupWithOne.coeHom_injective.eq_iff]
  have hinf : ∀ (α : Type) [Finite α] {L₁ L₂ : _root_.Language α},
      L₁ ∈ ProgSemigroupVariety α W → L₂ ∈ ProgSemigroupVariety α W →
        L₁ ⊓ L₂ ∈ ProgSemigroupVariety α W := fun α _ L₁ L₂ h₁ h₂ ↦ by
    have hEq : (L₁ᶜ + L₂ᶜ)ᶜ = L₁ ⊓ L₂ :=
      Set.ext fun x ↦
        ⟨fun hx ↦ ⟨by_contra fun h ↦ hx ((_root_.Language.mem_add _ _ x).2 (.inl h)),
            by_contra fun h ↦ hx ((_root_.Language.mem_add _ _ x).2 (.inr h))⟩,
          fun ⟨ha, hb⟩ hx ↦ ((_root_.Language.mem_add _ _ x).1 hx).elim (· ha) (· hb)⟩
    exact hEq ▸ hcompl α (hadd α (hcompl α h₁) (hcompl α h₂))
  have hquot : ∀ (α : Type) [Finite α] (u v : List α) {L : _root_.Language α},
      L ∈ ProgSemigroupVariety α W →
        PaperLib.Language.twoSidedQuotient u v L ∈ ProgSemigroupVariety α W :=
    fun α _ u v _ ⟨S, _, _, _, hWS, s, hs, hP⟩ ↦ by
      refine ⟨S, inferInstance, inferInstance, inferInstance, hWS,
        fun n ↦ s (1 * n + (u.length + v.length)),
        hpoly_lin hs 1 (u.length + v.length), fun n hn ↦ ?_⟩
      let N := u.length + n + v.length
      have hN_pos : 0 < N := by omega
      obtain ⟨P, F, hPF, hPlen⟩ := hP N hN_pos
      let tr : Instruction (Fin N) α S → Instruction (Fin n) α S := fun I ↦
        if h₁ : I.var.val < u.length then
          ⟨⟨0, hn⟩, fun _ ↦ I.select (u[I.var.val]'h₁)⟩
        else if h₂ : I.var.val < u.length + n then
          ⟨⟨I.var.val - u.length, by omega⟩, I.select⟩
        else
          ⟨⟨0, hn⟩, fun _ ↦ I.select (v[I.var.val - (u.length + n)]'(by
            have := I.var.isLt; omega))⟩
      let P' : SemigroupProgram (Fin n) α S := ⟨tr P.head, P.tail.map tr⟩
      refine ⟨P', F, fun x ↦ ?_, ?_⟩
      · let y : Fin N → α := fun i ↦
          if h₁ : i.val < u.length then u[i.val]'h₁
          else if h₂ : i.val < u.length + n then x ⟨i.val - u.length, by omega⟩
          else v[i.val - (u.length + n)]'(by have := i.isLt; omega)
        have hofFn : List.ofFn y = u ++ List.ofFn x ++ v := by
          apply List.ext_getElem
          · simp [N, Nat.add_assoc]
          · intro i hi₁ hi₂
            rw [List.getElem_ofFn]
            dsimp [y]
            by_cases h₁ : i < u.length
            · simp only [h₁, ↓reduceDIte]
              rw [List.getElem_append_left
                  (by rw [List.length_append, List.length_ofFn]; omega),
                List.getElem_append_left h₁]
            · simp only [h₁, ↓reduceDIte]
              by_cases h₂ : i < u.length + n
              · simp only [h₂, ↓reduceDIte]
                rw [List.getElem_append_left
                    (by rw [List.length_append, List.length_ofFn]; exact h₂),
                  List.getElem_append_right (Nat.not_lt.mp h₁), List.getElem_ofFn]
              · simp only [h₂, ↓reduceDIte]
                rw [List.getElem_append_right
                  (by rw [List.length_append, List.length_ofFn]; omega)]
                simp
        have hlist_eq : (semProgToList P').map (fun I ↦ I.eval x) =
            (semProgToList P).map (fun I ↦ I.eval y) := by
          dsimp [P', semProgToList]
          have h1 : ∀ I : Instruction (Fin N) α S, (tr I).eval x = I.eval y := fun I ↦ by
            dsimp [tr, y, Instruction.eval]
            split_ifs <;> rfl
          simp [List.map_map, Function.comp_def, h1]
        have hev_eq : P'.eval x = P.eval y := by
          have hx1 := semProg_eval_eq_evalMorph P' x
          have hy1 := semProg_eval_eq_evalMorph P y
          rw [hlist_eq] at hx1
          exact SemigroupWithOne.coeHom_injective (hx1.symm.trans hy1)
        rw [Language.slice_eq_true_iff, PaperLib.Language.mem_twoSidedQuotient, ← hofFn,
          ← Language.slice_eq_true_iff, hPF y, hev_eq]
      · dsimp only [P']
        rcases P with ⟨_, _⟩
        simp only [SemigroupProgram.length_mk, List.length_map] at hPlen ⊢
        have hN_eq : N = 1 * n + (u.length + v.length) := by omega
        rwa [← hN_eq]
  have hlm : ∀ (α β : Type) [Finite α] [Finite β] {k : ℕ}, 0 < k →
      ∀ {μ : _root_.Language.Hom α β}, (∀ a : α, (μ [a]).length = k) →
        ∀ {L : _root_.Language β}, L ∈ ProgSemigroupVariety β W →
          L.preimage μ ∈ ProgSemigroupVariety α W :=
    fun α β _ _ k hk_pos μ hk _ ⟨S, _, _, _, hWS, s, hs, hP⟩ ↦ by
      refine ⟨S, inferInstance, inferInstance, inferInstance, hWS, fun n ↦ s (k * n + 0),
        hpoly_lin hs k 0, fun n hn ↦ ?_⟩
      obtain ⟨P, F, hPF, hPlen⟩ := hP (k * n) (Nat.mul_pos hk_pos hn)
      let tr : Instruction (Fin (k * n)) β S → Instruction (Fin n) α S := fun I ↦
        ⟨⟨I.var.val / k, Nat.div_lt_of_lt_mul I.var.isLt⟩, fun a ↦
          I.select ((μ [a])[I.var.val % k]'(by rw [hk a]; exact Nat.mod_lt _ hk_pos))⟩
      let P' : SemigroupProgram (Fin n) α S := ⟨tr P.head, P.tail.map tr⟩
      refine ⟨P', F, fun x ↦ ?_, ?_⟩
      · let y : Fin (k * n) → β := fun j ↦
          (μ [x ⟨j.val / k, Nat.div_lt_of_lt_mul j.isLt⟩])[j.val % k]'(by
            rw [hk]; exact Nat.mod_lt _ hk_pos)
        have hofFn : List.ofFn y = μ (List.ofFn x) := by
          have hblock : ∀ (m : ℕ) (f : Fin m → α),
              List.ofFn (fun j : Fin (k * m) ↦
                (μ [f ⟨j.val / k, Nat.div_lt_of_lt_mul j.isLt⟩])[j.val % k]'(by
                  rw [hk]; exact Nat.mod_lt _ hk_pos)) = μ (List.ofFn f) := by
            intro m; induction m with
            | zero => intro f; simp
            | succ m ih =>
              intro f
              rw [List.ofFn_succ, ← List.singleton_append, _root_.Language.Hom.map_append,
                ← ih (fun i ↦ f i.succ)]
              apply List.ext_getElem
              · simp [hk (f 0), Nat.mul_succ, Nat.add_comm]
              · intro j hj₁ hj₂
                rw [List.getElem_ofFn]
                by_cases hlt : j < k
                · rw [List.getElem_append_left (by rw [hk]; exact hlt)]
                  simp [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
                · have hge : k ≤ j := Nat.not_lt.mp hlt
                  rw [List.getElem_append_right (by rw [hk]; exact hge), List.getElem_ofFn]
                  have hdivS : j / k = (j - k) / k + 1 := by
                    conv_lhs => rw [← Nat.sub_add_cancel hge]
                    exact Nat.add_div_right (j - k) hk_pos
                  have hmodS : j % k = (j - k) % k := by
                    conv_lhs => rw [← Nat.sub_add_cancel hge]
                    exact Nat.add_mod_right (j - k) k
                  have hj_lt : j < k * (m + 1) := by rwa [List.length_ofFn] at hj₁
                  have hfin : (⟨j / k, Nat.div_lt_of_lt_mul hj_lt⟩ : Fin (m + 1)) =
                      Fin.succ ⟨(j - k) / k, by
                        have := Nat.div_lt_of_lt_mul hj_lt; omega⟩ := by
                    ext; exact hdivS
                  simp [hfin, hk (f 0), hmodS]
          exact hblock n x
        have hlist_eq : (semProgToList P').map (fun I ↦ I.eval x) =
            (semProgToList P).map (fun I ↦ I.eval y) := by
          dsimp [P', semProgToList, tr, y, Instruction.eval]
          simp [List.map_map, Function.comp_def]
        have hev_eq : P'.eval x = P.eval y := by
          have hx1 := semProg_eval_eq_evalMorph P' x
          have hy1 := semProg_eval_eq_evalMorph P y
          rw [hlist_eq] at hx1
          exact SemigroupWithOne.coeHom_injective (hx1.symm.trans hy1)
        rw [Language.slice_eq_true_iff, _root_.Language.mem_preimage, ← hofFn,
          ← Language.slice_eq_true_iff, hPF y, hev_eq]
      · dsimp only [P']
        rcases P with ⟨_, _⟩
        simp only [SemigroupProgram.length_mk, List.length_map, Nat.add_zero] at hPlen ⊢
        exact hPlen
  exact ⟨hzero, hcompl, hadd, hinf, hquot, hlm⟩

end Papers.arxiv_2101_07495
