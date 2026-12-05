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
public import Papers.arxiv_2101_07495.Locality

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Inclusion `L(V * D) ⊆ L(LV)` for Every Variety of Finite Monoids `V` (`arXiv:2101.07495`)

Under standard Lean axioms, this module formalizes the forward inclusion of the delay-wreath
locality characterization (`Section 2, p. 4` & `Section 4`):

* `semEval` and `semEval_append`: non-empty word evaluation `α⁺ → T` in a semigroup `T`.
* `delayWreathLang_subset_localSemigroupVariety`: for every variety of finite monoids `V` and every
  finite non-empty alphabet `α`, `{L | DelayWreathLang α V L} ⊆ SemigroupVarietyLang α (LV)`.
* `delayWreathLang_exists_fintype`: finite-union closure of `DelayWreathLang α V`.
-/

public section

namespace Papers.arxiv_2101_07495

open PaperLib Cslib

/-- Non-empty word evaluation `α⁺ → T` induced by `ψ : α → T` in a semigroup `T`. -/
@[expose]
def semEval {α T : Type*} [Semigroup T] (ψ : α → T) :
    ∀ (w : List α), w ≠ [] → T
  | [], h => absurd rfl h
  | [a], _ => ψ a
  | a :: b :: rest, _ => ψ a * semEval ψ (b :: rest) (List.cons_ne_nil b rest)

/-- `semEval ψ` is a semigroup homomorphism on non-empty words under list concatenation. -/
theorem semEval_append {α T : Type*} [Semigroup T] (ψ : α → T) :
    ∀ {u v : List α} (hu : u ≠ []) (hv : v ≠ []),
      semEval ψ (u ++ v) (List.append_ne_nil_of_left_ne_nil hu v) =
        semEval ψ u hu * semEval ψ v hv
  | [], _, hu, _ => absurd rfl hu
  | [a], v, _, hv => by
    obtain ⟨b, rest, rfl⟩ := List.exists_cons_of_ne_nil hv
    rfl
  | a :: b :: rest, v, _, hv => by
    have ih := semEval_append ψ (u := b :: rest) (List.cons_ne_nil b rest) hv
    change ψ a * semEval ψ ((b :: rest) ++ v) _ =
      (ψ a * semEval ψ (b :: rest) _) * semEval ψ v hv
    rw [ih, mul_assoc]

@[ext]
private structure LocalDelayTrans (α : Type*) (k : ℕ) (N : Type*) where
  fn : BoundedWord α k → N
  next : BoundedWord α k → BoundedWord α k

private instance instFiniteLocalDelayTrans (α : Type*) [Finite α] (k : ℕ) (N : Type*)
    [Finite N] : Finite (LocalDelayTrans α k N) :=
  Finite.of_equiv ((BoundedWord α k → N) × (BoundedWord α k → BoundedWord α k))
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun t ↦ (t.fn, t.next)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private instance instMonoidLocalDelayTrans (α : Type*) (k : ℕ) (N : Type*) [Monoid N] :
    Monoid (LocalDelayTrans α k N) where
  mul t₁ t₂ :=
    { fn := fun h ↦ t₁.fn h * t₂.fn (t₁.next h)
      next := fun h ↦ t₂.next (t₁.next h) }
  one := { fn := fun _ ↦ 1, next := id }
  mul_assoc _ _ _ := LocalDelayTrans.ext (funext fun _ ↦ mul_assoc _ _ _) (funext fun _ ↦ rfl)
  one_mul _ := LocalDelayTrans.ext (funext fun _ ↦ one_mul _) (funext fun _ ↦ rfl)
  mul_one _ := LocalDelayTrans.ext (funext fun _ ↦ mul_one _) (funext fun _ ↦ rfl)

private lemma contains_syntacticSemigroup_of_congr {V : MonoidVariety} {α : Type}
    [Nonempty α] {L : _root_.Language α} (hreg : L.IsRegular)
    {T : Type*} [Semigroup T] [Finite T] (hVT : V.IsLocally T) (ψ : α → T)
    (hcongr : ∀ {w₁ w₂ : List α} (hw₁ : w₁ ≠ []) (hw₂ : w₂ ≠ []),
      semEval ψ w₁ hw₁ = semEval ψ w₂ hw₂ →
      ∀ x y : List α, x ++ w₁ ++ y ∈ L ↔ x ++ w₂ ++ y ∈ L) :
    V.localSemigroupVariety.Contains (SyntacticSemigroup L) := by
  classical
  have _ : Finite L.SyntacticMonoid :=
    (_root_.Language.IsRegular.iff_finite_syntacticMonoid L).mp hreg
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have _ : Nonempty T := ⟨ψ a₀⟩
  let U : Subsemigroup T :=
    { carrier := {t | ∃ (w : List α) (hw : w ≠ []), semEval ψ w hw = t}
      mul_mem' := by
        rintro _ _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, rfl⟩
        exact ⟨w₁ ++ w₂, List.append_ne_nil_of_left_ne_nil hw₁ w₂, semEval_append ψ hw₁ hw₂⟩ }
  let g : U →ₙ* SyntacticSemigroup L :=
    { toFun := fun u ↦
        let w := Classical.choose u.2
        let hw : w ≠ [] := Classical.choose (Classical.choose_spec u.2)
        ⟨L.homSyntacticMonoid (FreeMonoid.ofList w), w, hw, rfl⟩
      map_mul' := fun u₁ u₂ ↦ Subtype.ext <| by
        let w₁ := Classical.choose u₁.2
        let hw₁ : w₁ ≠ [] := Classical.choose (Classical.choose_spec u₁.2)
        have h₁ : semEval ψ w₁ hw₁ = u₁.1 := Classical.choose_spec (Classical.choose_spec u₁.2)
        let w₂ := Classical.choose u₂.2
        let hw₂ : w₂ ≠ [] := Classical.choose (Classical.choose_spec u₂.2)
        have h₂ : semEval ψ w₂ hw₂ = u₂.1 := Classical.choose_spec (Classical.choose_spec u₂.2)
        let w₁₂ := Classical.choose (u₁ * u₂).2
        let hw₁₂ : w₁₂ ≠ [] := Classical.choose (Classical.choose_spec (u₁ * u₂).2)
        have h₁₂ : semEval ψ w₁₂ hw₁₂ = (u₁ * u₂).1 :=
          Classical.choose_spec (Classical.choose_spec (u₁ * u₂).2)
        change L.homSyntacticMonoid (FreeMonoid.ofList w₁₂) =
          L.homSyntacticMonoid (FreeMonoid.ofList w₁) *
            L.homSyntacticMonoid (FreeMonoid.ofList w₂)
        rw [← map_mul, ← FreeMonoid.ofList_append]
        apply _root_.Language.homSyntacticMonoid_iff_myhillCongruence.mpr
        apply hcongr hw₁₂ (List.append_ne_nil_of_left_ne_nil hw₁ w₂)
        rw [h₁₂, semEval_append ψ hw₁ hw₂, h₁, h₂]
        rfl }
  have hg_surj : Function.Surjective g := by
    rintro ⟨m, w, hw, rfl⟩
    let u : U := ⟨semEval ψ w hw, w, hw, rfl⟩
    refine ⟨u, Subtype.ext ?_⟩
    let w' := Classical.choose u.2
    let hw' : w' ≠ [] := Classical.choose (Classical.choose_spec u.2)
    have h' : semEval ψ w' hw' = semEval ψ w hw :=
      Classical.choose_spec (Classical.choose_spec u.2)
    change L.homSyntacticMonoid (FreeMonoid.ofList w') =
      L.homSyntacticMonoid (FreeMonoid.ofList w)
    exact _root_.Language.homSyntacticMonoid_iff_myhillCongruence.mpr (hcongr hw' hw h')
  exact V.localSemigroupVariety.contains_of_divides
    ((MonoidVariety.contains_localSemigroupVariety_iff V T).mpr hVT)
    ⟨U, g, hg_surj⟩

/-- For every variety of finite monoids `V` and every finite non-empty alphabet `α`, every language
in `L(V * D)` has its syntactic semigroup in `LV`. -/
theorem delayWreathLang_subset_localSemigroupVariety (V : MonoidVariety) (α : Type)
    [Finite α] [Nonempty α] :
    {L : _root_.Language α | DelayWreathLang α V L} ⊆
      SemigroupVarietyLang α V.localSemigroupVariety := by
  intro L hL
  induction hL with
  | of_last_letters k S_last =>
    have hreg : _root_.Language.IsRegular {w | lastLetters k w ∈ S_last} :=
      delayWreathLang_isRegular (DelayWreathLang.of_last_letters (V := V) k S_last)
    refine ⟨hreg, ?_⟩
    let T := {b : BoundedWord α (k + 1) // b.1 ≠ []}
    have _ : Finite T := Subtype.finite
    have hdrop_left : ∀ x y : List α,
        (x.drop (x.length - (k + 1)) ++ y).drop
          ((x.drop (x.length - (k + 1)) ++ y).length - (k + 1)) =
        (x ++ y).drop ((x ++ y).length - (k + 1)) := fun x y ↦ by
      rcases le_or_gt x.length (k + 1) with hle | hgt
      · rw [show x.length - (k + 1) = 0 by omega, List.drop_zero]
      · have hx_dl : (x.drop (x.length - (k + 1))).length = k + 1 := by
          rw [List.length_drop]; omega
        have ha : (x.drop (x.length - (k + 1)) ++ y).length - (k + 1) = y.length := by
          rw [List.length_append, hx_dl, Nat.add_sub_cancel_left]
        have hb : (x ++ y).length - (k + 1) = (x.length - (k + 1)) + y.length := by
          rw [List.length_append]; omega
        rw [ha, hb, drop_add_eq, List.drop_append_of_le_length (Nat.sub_le _ _)]
    have hdrop_right : ∀ x y : List α,
        (x ++ y.drop (y.length - (k + 1))).drop
          ((x ++ y.drop (y.length - (k + 1))).length - (k + 1)) =
        (x ++ y).drop ((x ++ y).length - (k + 1)) := fun x y ↦ by
      rcases le_or_gt y.length (k + 1) with hle | hgt
      · rw [show y.length - (k + 1) = 0 by omega, List.drop_zero]
      · have hy_dl : (y.drop (y.length - (k + 1))).length = k + 1 := by
          rw [List.length_drop]; omega
        have ha : (x ++ y.drop (y.length - (k + 1))).length - (k + 1) = x.length := by
          rw [List.length_append, hy_dl, Nat.add_sub_cancel]
        have hb : (x ++ y).length - (k + 1) = x.length + (y.length - (k + 1)) := by
          rw [List.length_append]; omega
        rw [ha, hb, List.drop_left, drop_add_eq, List.drop_left]
    let instT : Semigroup T :=
      { mul := fun u v ↦ ⟨lastLetters (k + 1) (u.1.1 ++ v.1.1), by
          rw [val_lastLetters]
          intro hnil
          have hlen0 := congrArg List.length hnil
          simp only [List.length_drop, List.length_append, List.length_nil] at hlen0
          have hv_pos : 0 < v.1.1.length := List.length_pos_iff.mpr v.2
          omega⟩
        mul_assoc := fun a b c ↦ Subtype.ext <| Subtype.ext <| by
          let ua : List α := a.1.1
          let ub : List α := b.1.1
          let uc : List α := c.1.1
          change ((ua ++ ub).drop ((ua ++ ub).length - (k + 1)) ++ uc).drop
              (((ua ++ ub).drop ((ua ++ ub).length - (k + 1)) ++ uc).length - (k + 1)) =
            (ua ++ (ub ++ uc).drop ((ub ++ uc).length - (k + 1))).drop
              ((ua ++ (ub ++ uc).drop ((ub ++ uc).length - (k + 1))).length - (k + 1))
          rw [hdrop_left (ua ++ ub) uc, hdrop_right ua (ub ++ uc), List.append_assoc] }
    let _ : Semigroup T := instT
    have hVT : V.IsLocally T := by
      intro e he
      have helen : e.1.1.length = k + 1 := by
        by_contra hne
        have hlt : e.1.1.length < k + 1 := lt_of_le_of_ne e.1.2 hne
        have hpos : 1 ≤ e.1.1.length := List.length_pos_iff.mpr e.2
        have hmul_len := congrArg (fun x : T ↦ x.1.1.length) he
        change ((e.1.1 ++ e.1.1).drop ((e.1.1 ++ e.1.1).length - (k + 1))).length =
          e.1.1.length at hmul_len
        simp only [List.length_drop, List.length_append] at hmul_len
        omega
      have habsorb : ∀ z : T, z * e = e := fun z ↦ Subtype.ext <| Subtype.ext <| by
        change (z.1.1 ++ e.1.1).drop ((z.1.1 ++ e.1.1).length - (k + 1)) = e.1.1
        rw [List.length_append, helen, Nat.add_sub_cancel, List.drop_left]
      have _ : Subsingleton (Semigroup.Corner e he) :=
        ⟨fun c₁ c₂ ↦ Semigroup.Corner.ext <| by
          rw [← c₁.mul_right, habsorb c₁.val, ← c₂.mul_right, habsorb c₂.val]⟩
      exact V.contains_of_subsingleton _
    let ψ : α → T := fun a ↦ ⟨⟨[a], Nat.succ_le_succ (Nat.zero_le k)⟩, List.cons_ne_nil a []⟩
    have hsemT : ∀ {w : List α} (hw : w ≠ []), (semEval ψ w hw).1 = lastLetters (k + 1) w := by
      intro w
      induction w with
      | nil => intro hw; exact absurd rfl hw
      | cons a rest ih =>
        intro _
        rcases rest with _ | ⟨b, rest'⟩
        · apply Subtype.ext; dsimp [semEval, ψ]; simp
        · have ih' := ih (List.cons_ne_nil b rest')
          change lastLetters (k + 1) ([a] ++ (semEval ψ (b :: rest') _).1.1) =
            lastLetters (k + 1) ([a] ++ (b :: rest'))
          rw [ih']
          exact Subtype.ext (hdrop_right [a] (b :: rest'))
    refine contains_syntacticSemigroup_of_congr hreg hVT ψ fun {w₁ w₂} hw₁ hw₂ hEq x y ↦ ?_
    have hlast12 : lastLetters (k + 1) w₁ = lastLetters (k + 1) w₂ := by
      rw [← hsemT hw₁, ← hsemT hw₂, hEq]
    change lastLetters k (x ++ w₁ ++ y) ∈ S_last ↔ lastLetters k (x ++ w₂ ++ y) ∈ S_last
    have hEq_k : lastLetters k (x ++ w₁ ++ y) = lastLetters k (x ++ w₂ ++ y) := by
      rcases lt_or_ge w₁.length (k + 1) with hlt₁ | hge₁
      · have hl1 : (lastLetters (k + 1) w₁).1 = w₁ := by
          rw [val_lastLetters, show w₁.length - (k + 1) = 0 by omega, List.drop_zero]
        have hlen₂ : w₂.length < k + 1 := by
          have h2 := congrArg (fun b : BoundedWord α (k + 1) ↦ b.1.length) hlast12
          rw [hl1, val_lastLetters, List.length_drop] at h2
          omega
        have hl2 : (lastLetters (k + 1) w₂).1 = w₂ := by
          rw [val_lastLetters, show w₂.length - (k + 1) = 0 by omega, List.drop_zero]
        have hw12 : w₁ = w₂ := by
          have := congrArg Subtype.val hlast12
          rwa [hl1, hl2] at this
        rw [hw12]
      · have hge₂ : k + 1 ≤ w₂.length := by
          have h2 := congrArg (fun b : BoundedWord α (k + 1) ↦ b.1.length) hlast12
          rw [val_lastLetters, val_lastLetters, List.length_drop, List.length_drop] at h2
          omega
        have hdrop_k : ∀ {w : List α}, k + 1 ≤ w.length →
            lastLetters k (x ++ w ++ y) =
              lastLetters k (((lastLetters (k + 1) w).1.drop 1) ++ y) := fun {w} hgw ↦ by
          apply Subtype.ext
          dsimp only [val_lastLetters]
          have hwk : (w.drop (w.length - (k + 1))).drop 1 = w.drop (w.length - k) := by
            rw [List.drop_drop, show w.length - (k + 1) + 1 = w.length - k by omega]
          rw [hwk]
          have ha : (x ++ w ++ y).length - k = x.length + ((w.length - k) + y.length) := by
            simp only [List.length_append]; omega
          have hw_dl : (w.drop (w.length - k)).length = k := by rw [List.length_drop]; omega
          have hb : (w.drop (w.length - k) ++ y).length - k = y.length := by
            rw [List.length_append, hw_dl, Nat.add_sub_cancel_left]
          rw [ha, hb, List.append_assoc x w y, drop_add_eq, List.drop_left, drop_add_eq,
            List.drop_append_of_le_length (Nat.sub_le _ _)]
        rw [hdrop_k hge₁, hdrop_k hge₂, hlast12]
    rw [hEq_k]
  | @of_tagged k L' hreg' hV' =>
    have hreg : _root_.Language.IsRegular {w | tagPrev k w ∈ L'} :=
      delayWreathLang_isRegular (.of_tagged k hreg' hV')
    refine ⟨hreg, ?_⟩
    let N := L'.SyntacticMonoid
    have _ : Finite N := (_root_.Language.IsRegular.iff_finite_syntacticMonoid L').mp hreg'
    let fN := L'.homSyntacticMonoid
    let FN : Set N := (fN ∘ FreeMonoid.ofList) '' L'
    have hFN : ∀ Z, Z ∈ L' ↔ fN (FreeMonoid.ofList Z) ∈ FN := fun Z ↦ by
      refine ⟨fun hZ ↦ ⟨Z, hZ, rfl⟩, ?_⟩
      rintro ⟨Y, hY, heq⟩
      have hmy := (_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp heq) [] []
      simp only [List.nil_append, List.append_nil] at hmy
      exact hmy.mp hY
    let φ : FreeMonoid α →* LocalDelayTrans α k N :=
      FreeMonoid.lift fun a ↦
        ⟨fun h ↦ fN (FreeMonoid.of (a, h)), fun h ↦ lastLetters k (h.1 ++ [a])⟩
    have hφ_eval : ∀ (u w : List α),
        (φ (FreeMonoid.ofList w)).next (lastLetters k u) = lastLetters k (u ++ w) ∧
        fN (FreeMonoid.ofList (tagPrev k (u ++ w))) =
          fN (FreeMonoid.ofList (tagPrev k u)) *
            (φ (FreeMonoid.ofList w)).fn (lastLetters k u) := by
      intro u w
      induction w using List.reverseRecOn with
      | nil =>
        simp only [List.append_nil, FreeMonoid.ofList_nil, map_one]
        exact ⟨rfl, (mul_one _).symm⟩
      | append_singleton w a ih =>
        have h1 : FreeMonoid.ofList (w ++ [a]) = FreeMonoid.ofList w * FreeMonoid.of a := by
          rw [FreeMonoid.ofList_append]; rfl
        rw [h1, map_mul, FreeMonoid.lift_eval_of]
        refine ⟨?_, ?_⟩
        · change lastLetters k (((φ (FreeMonoid.ofList w)).next (lastLetters k u)).1 ++ [a]) = _
          rw [ih.1, ← List.append_assoc]
          exact lastLetters_append_singleton k (u ++ w) a
        · rw [← List.append_assoc, tagPrev_append_singleton, FreeMonoid.ofList_append, map_mul,
            ih.2, FreeMonoid.ofList_singleton, mul_assoc]
          change _ * (_ * fN (FreeMonoid.of (a, lastLetters k (u ++ w)))) =
            _ * ((φ (FreeMonoid.ofList w)).fn (lastLetters k u) *
              fN (FreeMonoid.of (a, (φ (FreeMonoid.ofList w)).next (lastLetters k u))))
          rw [ih.1]
    have hφ_next_any : ∀ (h : BoundedWord α k) (w : List α),
        (φ (FreeMonoid.ofList w)).next h = lastLetters k (h.1 ++ w) := fun h w ↦ by
      have hlast_h : lastLetters k h.1 = h := by
        apply Subtype.ext; dsimp only [val_lastLetters]
        rw [show h.1.length - k = 0 by have := h.2; omega, List.drop_zero]
      conv_lhs => rw [← hlast_h]
      exact (hφ_eval h.1 w).1
    let T_sub : Subsemigroup (LocalDelayTrans α k N) :=
      { carrier := {m | ∃ w : List α, w ≠ [] ∧ φ (FreeMonoid.ofList w) = m}
        mul_mem' := by
          rintro _ _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, _, rfl⟩
          exact ⟨w₁ ++ w₂, List.append_ne_nil_of_left_ne_nil hw₁ w₂,
            by rw [FreeMonoid.ofList_append, map_mul]⟩ }
    let T := ↥T_sub
    have _ : Finite T := Subtype.finite
    have hVT : V.IsLocally T := by
      intro e he
      rcases e.2 with ⟨w_e, hwe_ne, hwe_eq⟩
      let w_long := (List.replicate (k + 1) w_e).flatten
      have hw_long_len : k ≤ w_long.length := by
        have h1 : ∀ r : ℕ, r ≤ (List.replicate r w_e).flatten.length := by
          intro r; induction r with
          | zero => exact Nat.zero_le 0
          | succ r ih =>
            rw [List.replicate_succ, List.flatten_cons, List.length_append]
            have := List.length_pos_iff.mpr hwe_ne; omega
        exact le_trans (Nat.le_succ k) (h1 (k + 1))
      have he_pow : ∀ r : ℕ, φ (FreeMonoid.ofList ((List.replicate (r + 1) w_e).flatten)) =
          e.1 := by
        intro r; induction r with
        | zero => simpa using hwe_eq
        | succ r ih =>
          rw [List.replicate_succ, List.flatten_cons, FreeMonoid.ofList_append, map_mul, hwe_eq, ih]
          exact congrArg Subtype.val he
      have hw_long_eq : φ (FreeMonoid.ofList w_long) = e.1 := he_pow k
      let h₀ : BoundedWord α k := lastLetters k w_long
      have he_next : ∀ h : BoundedWord α k, e.1.next h = h₀ := fun h ↦ by
        rw [← hw_long_eq, hφ_next_any]
        apply Subtype.ext
        dsimp [h₀, val_lastLetters]
        have ha : (h.1 ++ w_long).length - k = h.1.length + (w_long.length - k) := by
          rw [List.length_append]; omega
        rw [ha, drop_add_eq, List.drop_left]
      let f₀ : N := e.1.fn h₀
      have hf₀ : IsIdempotentElem f₀ := by
        have hmul := congrArg (fun m : LocalDelayTrans α k N ↦ m.fn h₀) (congrArg Subtype.val he)
        change e.1.fn h₀ * e.1.fn (e.1.next h₀) = e.1.fn h₀ at hmul
        rwa [he_next h₀] at hmul
      have hc_next : ∀ c : Semigroup.Corner e he, c.val.1.next h₀ = h₀ := fun c ↦ by
        have h1 := congrArg (fun x : T ↦ x.1.next h₀) c.mul_right
        change e.1.next (c.val.1.next h₀) = c.val.1.next h₀ at h1
        rw [he_next] at h1
        exact h1.symm
      let proj : Semigroup.Corner e he →* Semigroup.Corner f₀ hf₀ :=
        { toFun := fun c ↦
            ⟨c.val.1.fn h₀,
              by
                have h1 := congrArg (fun x : T ↦ x.1.fn h₀) c.mul_left
                change e.1.fn h₀ * c.val.1.fn (e.1.next h₀) = c.val.1.fn h₀ at h1
                rwa [he_next h₀] at h1,
              by
                have h2 := congrArg (fun x : T ↦ x.1.fn h₀) c.mul_right
                change c.val.1.fn h₀ * e.1.fn (c.val.1.next h₀) = c.val.1.fn h₀ at h2
                rwa [hc_next c] at h2⟩
          map_one' := rfl
          map_mul' := fun c₁ c₂ ↦ Semigroup.Corner.ext <| by
            change c₁.val.1.fn h₀ * c₂.val.1.fn (c₁.val.1.next h₀) =
              c₁.val.1.fn h₀ * c₂.val.1.fn h₀
            rw [hc_next c₁] }
      have hproj_inj : Function.Injective proj := fun c₁ c₂ hEq ↦ by
        have hfn₀ : c₁.val.1.fn h₀ = c₂.val.1.fn h₀ := congrArg Semigroup.Corner.val hEq
        apply Semigroup.Corner.ext
        apply Subtype.ext
        apply LocalDelayTrans.ext
        · funext h
          have h1 := congrArg (fun x : T ↦ x.1.fn h) c₁.mul_left
          have h2 := congrArg (fun x : T ↦ x.1.fn h) c₂.mul_left
          change e.1.fn h * c₁.val.1.fn (e.1.next h) = c₁.val.1.fn h at h1
          change e.1.fn h * c₂.val.1.fn (e.1.next h) = c₂.val.1.fn h at h2
          rw [he_next h] at h1 h2
          rw [← h1, ← h2, hfn₀]
        · funext h
          have h1 := congrArg (fun x : T ↦ x.1.next h) c₁.mul_right
          have h2 := congrArg (fun x : T ↦ x.1.next h) c₂.mul_right
          change e.1.next (c₁.val.1.next h) = c₁.val.1.next h at h1
          change e.1.next (c₂.val.1.next h) = c₂.val.1.next h at h2
          rw [he_next] at h1 h2
          rw [← h1, ← h2]
      exact V.contains_of_divides
        (V.contains_of_divides hV' (corner_monoidDivides hf₀))
        (MonoidDivides.of_injective proj hproj_inj)
    let ψ : α → T := fun a ↦ ⟨φ (FreeMonoid.of a), [a], List.cons_ne_nil a [], rfl⟩
    have hsemT : ∀ {w : List α} (hw : w ≠ []), (semEval ψ w hw).1 = φ (FreeMonoid.ofList w) := by
      intro w
      induction w with
      | nil => intro hw; exact absurd rfl hw
      | cons a rest ih =>
        intro _
        rcases rest with _ | ⟨b, rest'⟩
        · rfl
        · have ih' := ih (List.cons_ne_nil b rest')
          change φ (FreeMonoid.of a) * (semEval ψ (b :: rest') _).1 =
            φ (FreeMonoid.ofList ([a] ++ (b :: rest')))
          rw [ih', FreeMonoid.ofList_append, map_mul]; rfl
    refine contains_syntacticSemigroup_of_congr hreg hVT ψ fun {w₁ w₂} hw₁ hw₂ hEq x y ↦ ?_
    have hφ12 : φ (FreeMonoid.ofList w₁) = φ (FreeMonoid.ofList w₂) := by
      rw [← hsemT hw₁, ← hsemT hw₂, hEq]
    change tagPrev k (x ++ w₁ ++ y) ∈ L' ↔ tagPrev k (x ++ w₂ ++ y) ∈ L'
    rw [hFN, hFN]
    have hdecomp : ∀ w : List α,
        fN (FreeMonoid.ofList (tagPrev k (x ++ w ++ y))) =
          fN (FreeMonoid.ofList (tagPrev k x)) *
            (φ (FreeMonoid.ofList w)).fn (lastLetters k x) *
            (φ (FreeMonoid.ofList y)).fn ((φ (FreeMonoid.ofList w)).next (lastLetters k x)) :=
      fun w ↦ by
        rw [(hφ_eval (x ++ w) y).2, (hφ_eval x w).2, ← (hφ_eval x w).1]
    rw [hdecomp w₁, hdecomp w₂, hφ12]
  | @union L₁ L₂ _ _ ih₁ ih₂ =>
    have hreg : (L₁ + L₂).IsRegular := Cslib.Language.IsRegular.add ih₁.1 ih₂.1
    refine ⟨hreg, ?_⟩
    have _ : Finite L₁.SyntacticMonoid :=
      (_root_.Language.IsRegular.iff_finite_syntacticMonoid L₁).mp ih₁.1
    have _ : Finite L₂.SyntacticMonoid :=
      (_root_.Language.IsRegular.iff_finite_syntacticMonoid L₂).mp ih₂.1
    have hloc₁ : V.IsLocally (SyntacticSemigroup L₁) :=
      (MonoidVariety.contains_localSemigroupVariety_iff V _).mp ih₁.2
    have hloc₂ : V.IsLocally (SyntacticSemigroup L₂) :=
      (MonoidVariety.contains_localSemigroupVariety_iff V _).mp ih₂.2
    let ψ : α → SyntacticSemigroup L₁ × SyntacticSemigroup L₂ := fun a ↦
      (⟨L₁.homSyntacticMonoid (FreeMonoid.of a), [a], List.cons_ne_nil a [], rfl⟩,
       ⟨L₂.homSyntacticMonoid (FreeMonoid.of a), [a], List.cons_ne_nil a [], rfl⟩)
    have hsem_pair : ∀ {w : List α} (hw : w ≠ []),
        ((semEval ψ w hw).1.1 = L₁.homSyntacticMonoid (FreeMonoid.ofList w)) ∧
        ((semEval ψ w hw).2.1 = L₂.homSyntacticMonoid (FreeMonoid.ofList w)) := by
      intro w; induction w with
      | nil => intro hw; exact absurd rfl hw
      | cons a rest ih =>
        intro _
        rcases rest with _ | ⟨b, rest'⟩
        · exact ⟨rfl, rfl⟩
        · obtain ⟨h1, h2⟩ := ih (List.cons_ne_nil b rest')
          refine ⟨?_, ?_⟩
          · change L₁.homSyntacticMonoid (FreeMonoid.of a) * (semEval ψ (b :: rest') _).1.1 =
              L₁.homSyntacticMonoid (FreeMonoid.ofList ([a] ++ (b :: rest')))
            rw [h1, FreeMonoid.ofList_append, map_mul]; rfl
          · change L₂.homSyntacticMonoid (FreeMonoid.of a) * (semEval ψ (b :: rest') _).2.1 =
              L₂.homSyntacticMonoid (FreeMonoid.ofList ([a] ++ (b :: rest')))
            rw [h2, FreeMonoid.ofList_append, map_mul]; rfl
    refine contains_syntacticSemigroup_of_congr hreg (MonoidVariety.isLocally_prod V hloc₁ hloc₂)
      ψ fun {w₁ w₂} hw₁ hw₂ hEq x y ↦ ?_
    have h1 : L₁.homSyntacticMonoid (FreeMonoid.ofList w₁) =
        L₁.homSyntacticMonoid (FreeMonoid.ofList w₂) := by
      rw [← (hsem_pair hw₁).1, ← (hsem_pair hw₂).1, hEq]
    have h2 : L₂.homSyntacticMonoid (FreeMonoid.ofList w₁) =
        L₂.homSyntacticMonoid (FreeMonoid.ofList w₂) := by
      rw [← (hsem_pair hw₁).2, ← (hsem_pair hw₂).2, hEq]
    exact (_root_.Language.mem_add L₁ L₂ _).trans
      ((or_congr ((_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp h1) x y)
        ((_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp h2) x y)).trans
        (_root_.Language.mem_add L₁ L₂ _).symm)
  | @inter L₁ L₂ _ _ ih₁ ih₂ =>
    have hreg : (L₁ ⊓ L₂).IsRegular := Cslib.Language.IsRegular.inf ih₁.1 ih₂.1
    refine ⟨hreg, ?_⟩
    have _ : Finite L₁.SyntacticMonoid :=
      (_root_.Language.IsRegular.iff_finite_syntacticMonoid L₁).mp ih₁.1
    have _ : Finite L₂.SyntacticMonoid :=
      (_root_.Language.IsRegular.iff_finite_syntacticMonoid L₂).mp ih₂.1
    have hloc₁ : V.IsLocally (SyntacticSemigroup L₁) :=
      (MonoidVariety.contains_localSemigroupVariety_iff V _).mp ih₁.2
    have hloc₂ : V.IsLocally (SyntacticSemigroup L₂) :=
      (MonoidVariety.contains_localSemigroupVariety_iff V _).mp ih₂.2
    let ψ : α → SyntacticSemigroup L₁ × SyntacticSemigroup L₂ := fun a ↦
      (⟨L₁.homSyntacticMonoid (FreeMonoid.of a), [a], List.cons_ne_nil a [], rfl⟩,
       ⟨L₂.homSyntacticMonoid (FreeMonoid.of a), [a], List.cons_ne_nil a [], rfl⟩)
    have hsem_pair : ∀ {w : List α} (hw : w ≠ []),
        ((semEval ψ w hw).1.1 = L₁.homSyntacticMonoid (FreeMonoid.ofList w)) ∧
        ((semEval ψ w hw).2.1 = L₂.homSyntacticMonoid (FreeMonoid.ofList w)) := by
      intro w; induction w with
      | nil => intro hw; exact absurd rfl hw
      | cons a rest ih =>
        intro _
        rcases rest with _ | ⟨b, rest'⟩
        · exact ⟨rfl, rfl⟩
        · obtain ⟨h1, h2⟩ := ih (List.cons_ne_nil b rest')
          refine ⟨?_, ?_⟩
          · change L₁.homSyntacticMonoid (FreeMonoid.of a) * (semEval ψ (b :: rest') _).1.1 =
              L₁.homSyntacticMonoid (FreeMonoid.ofList ([a] ++ (b :: rest')))
            rw [h1, FreeMonoid.ofList_append, map_mul]; rfl
          · change L₂.homSyntacticMonoid (FreeMonoid.of a) * (semEval ψ (b :: rest') _).2.1 =
              L₂.homSyntacticMonoid (FreeMonoid.ofList ([a] ++ (b :: rest')))
            rw [h2, FreeMonoid.ofList_append, map_mul]; rfl
    refine contains_syntacticSemigroup_of_congr hreg (MonoidVariety.isLocally_prod V hloc₁ hloc₂)
      ψ fun {w₁ w₂} hw₁ hw₂ hEq x y ↦ ?_
    have h1 : L₁.homSyntacticMonoid (FreeMonoid.ofList w₁) =
        L₁.homSyntacticMonoid (FreeMonoid.ofList w₂) := by
      rw [← (hsem_pair hw₁).1, ← (hsem_pair hw₂).1, hEq]
    have h2 : L₂.homSyntacticMonoid (FreeMonoid.ofList w₁) =
        L₂.homSyntacticMonoid (FreeMonoid.ofList w₂) := by
      rw [← (hsem_pair hw₁).2, ← (hsem_pair hw₂).2, hEq]
    exact and_congr ((_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp h1) x y)
      ((_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp h2) x y)

/-- Finite unions over a `Finite` index belong to `DelayWreathLang α V`. -/
theorem delayWreathLang_exists_fintype {α : Type} {V : MonoidVariety}
    {ι : Type*} [Finite ι] {L_of : ι → _root_.Language α}
    (h : ∀ i : ι, DelayWreathLang α V (L_of i)) :
    DelayWreathLang α V ({w | ∃ i : ι, w ∈ L_of i} : _root_.Language α) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let L_fin (T : Finset ι) : _root_.Language α := {w | ∃ i ∈ T, w ∈ L_of i}
  have hfin : ∀ T : Finset ι, DelayWreathLang α V (L_fin T) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have hEq : L_fin ∅ = 0 := by
        ext w; change (∃ i ∈ (∅ : Finset ι), w ∈ L_of i) ↔ False; simp
      rw [hEq]
      exact delayWreathLang_zero α V
    | @insert a T _ ih =>
      have hEq : L_fin (insert a T) = L_of a + L_fin T := by
        ext w
        rw [_root_.Language.mem_add]
        change (∃ i ∈ insert a T, w ∈ L_of i) ↔ w ∈ L_of a ∨ ∃ i ∈ T, w ∈ L_of i
        simp
      rw [hEq]
      exact .union (h a) ih
  have hEq : ({w : List α | ∃ i : ι, w ∈ L_of i} : _root_.Language α) = L_fin Finset.univ := by
    ext w; simp [L_fin]
  rw [hEq]
  exact hfin Finset.univ

end Papers.arxiv_2101_07495
