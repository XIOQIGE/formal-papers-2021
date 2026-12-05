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

public import PaperLib.Computability.AlgorithmicRandomness.TreeMartingale
public import PaperLib.Computability.ComputableAnalysis.CauchyReal

import PaperLib.Computability.Primrec.NormalForm
import TauCeti.Computability.RE

/-!
# Rational Open and Closed Boxes on Product Spaces and Effective RE Certification

Constructive open-box and closed-box topology on real product spaces `α → ℝ`, dyadic Cauchy
certification, and `REPred` open-box membership for Cauchy-computable sequences:

1. **Internal computability and `REPred` combinators**: helper computability lemmas for `List`
   folds/filters/maps and `REPred` closure under `∧`, `∨`, existential quantification, and
   universal quantification over finite lists.
2. **Rational open boxes (`RatBound`, `RatBox`, `evalRatBound`, `evalRatBox`)**: finite lists of
   strict rational coordinate constraints on `α → ℝ`, product-topology openness
   (`isOpen_setOf_evalRatBox`), and the topological basis theorem
   `exists_ratBox_mem_subset_of_isOpen`.
3. **Closed rational boxes (`evalClosedRatBox`, `complBoxes`)**: closed box complements as finite
   unions of `RatBox`es and shrink-to-interior extraction
   `exists_ratBox_closed_subset_of_isOpen`.
4. **Dyadic Cauchy certification (`ratBoundCertAt`, `ratBoxCertAt`)**: uniform computability and
   `REPred` open-box membership for sequences with computable `2 ^ (-p)` rational approximations
   and `cauchyRepReal`-computable sequences.

## Main declarations

- `Papers.arxiv_2112_14416.RatBound`, `Papers.arxiv_2112_14416.RatBox`,
  `Papers.arxiv_2112_14416.evalRatBound`, `Papers.arxiv_2112_14416.evalRatBox`,
  `Papers.arxiv_2112_14416.evalClosedRatBound`, `Papers.arxiv_2112_14416.evalClosedRatBox`,
  `Papers.arxiv_2112_14416.complBoxes`,
  `Papers.arxiv_2112_14416.isOpen_setOf_evalRatBox`,
  `Papers.arxiv_2112_14416.exists_ratBox_mem_subset_of_isOpen`,
  `Papers.arxiv_2112_14416.exists_ratBox_closed_subset_of_isOpen`.
- `Papers.arxiv_2112_14416.ratBoundCertAt`, `Papers.arxiv_2112_14416.ratBoxCertAt`,
  `Papers.arxiv_2112_14416.evalRatBox_iff_exists_ratBoxCertAt`,
  `Papers.arxiv_2112_14416.computable₂_ratBoxCertAt`,
  `Papers.arxiv_2112_14416.rePred_evalRatBox_of_cauchy`,
  `Papers.arxiv_2112_14416.rePred_evalRatBox_of_isComputableMap_cauchyRepReal`.

## Source correspondence

Corresponds to `generalizebetting3combine.tex`:

- Footnote `\label{singfootnote0}` and Claim `\label{singeqgen1}` (lines 71–131, effective
  compactness and c.e. rational-box certification for computable supermartingale sequences):
  `RatBound`, `RatBox`, `evalRatBox`, `evalClosedRatBox`, `complBoxes`,
  `exists_ratBox_mem_subset_of_isOpen`, `exists_ratBox_closed_subset_of_isOpen`, `ratBoxCertAt`,
  `evalRatBox_iff_exists_ratBoxCertAt`, `rePred_evalRatBox_of_cauchy`,
  `rePred_evalRatBox_of_isComputableMap_cauchyRepReal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_14416

open Computability
open scoped Topology

/-! ### 1. Internal computability and `REPred` combinators -/

section ComputabilityCombinators

lemma computablePred_eq {σ β : Type*} [Primcodable σ] [Primcodable β]
    {f g : σ → β} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun s ↦ f s = g s := by
  let _ := Classical.decEq β
  have hdec : Computable fun s ↦ decide (Encodable.encode (f s) = Encodable.encode (g s)) :=
    (PrimrecRel.decide (Primrec.eq (α := ℕ))).to_comp.comp
      (Primrec.encode.to_comp.comp hf) (Primrec.encode.to_comp.comp hg)
  exact (hdec.of_eq fun s ↦ by simp [Encodable.encode_inj]).computablePred

lemma computable_eq_bool {σ β : Type*} [Primcodable σ] [Primcodable β] [DecidableEq β]
    {f g : σ → β} (hf : Computable f) (hg : Computable g) :
    Computable fun s ↦ decide (f s = g s) :=
  (computablePred_eq hf hg).decide

lemma computablePred_rat_lt_of {σ : Type*} [Primcodable σ]
    {f g : σ → ℚ} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun s ↦ f s < g s := by
  obtain ⟨flt, hflt, heq⟩ := ComputablePred.computable_iff.mp computablePred_rat_lt
  refine Computable.computablePred <| (hflt.comp (hf.pair hg)).of_eq fun s ↦ ?_
  have hs := congr_fun heq (f s, g s)
  dsimp only at hs
  exact Bool.eq_iff_iff.mpr ((Eq.to_iff hs).symm.trans decide_eq_true_iff.symm)

lemma computable_rat_lt_bool {σ : Type*} [Primcodable σ]
    {f g : σ → ℚ} (hf : Computable f) (hg : Computable g) :
    Computable fun s ↦ decide (f s < g s) :=
  (computablePred_rat_lt_of hf hg).decide

lemma computable_list_foldl {σ β γ : Type*}
    [Primcodable σ] [Primcodable β] [Primcodable γ]
    {f : σ → List β} {init : σ → γ} {step : σ × γ × β → γ}
    (hf : Computable f) (hinit : Computable init) (hstep : Computable step) :
    Computable fun s ↦ (f s).foldl (fun acc b ↦ step (s, acc, b)) (init s) := by
  have hbody := Computable.option_casesOn (α := σ × (ℕ × γ))
    (Computable.list_getElem?.comp (hf.comp Computable.fst) (Computable.fst.comp Computable.snd))
    (Computable.snd.comp Computable.snd)
    (hstep.comp ((Computable.fst.comp Computable.fst).pair
      ((Computable.snd.comp (Computable.snd.comp Computable.fst)).pair Computable.snd))).to₂
  have hrec := Computable.nat_rec (α := σ × ℕ) Computable.snd (hinit.comp Computable.fst)
    (hbody.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂
  refine (hrec.comp (Computable.id.pair (Computable.list_length.comp hf))).of_eq fun s ↦ ?_
  suffices ∀ k : ℕ,
      Nat.rec (init s) (fun k acc ↦ Option.casesOn (f s)[k]? acc fun b ↦ step (s, acc, b)) k =
      ((f s).take k).foldl (fun acc b ↦ step (s, acc, b)) (init s) by
    simpa using this (f s).length
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only; rw [ih]
    by_cases hk : k < (f s).length
    · rw [List.getElem?_eq_getElem hk, List.take_succ_eq_append_getElem hk, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
    · have hle : (f s).length ≤ k := not_lt.mp hk
      rw [List.getElem?_eq_none hle, List.take_of_length_le hle,
        List.take_of_length_le (hle.trans (Nat.le_succ k))]

lemma computable_list_foldr {σ β γ : Type*}
    [Primcodable σ] [Primcodable β] [Primcodable γ]
    {f : σ → List β} {init : σ → γ} {step : σ × β × γ → γ}
    (hf : Computable f) (hinit : Computable init) (hstep : Computable step) :
    Computable fun s ↦ (f s).foldr (fun b acc ↦ step (s, b, acc)) (init s) := by
  have hrev : Computable fun s ↦ (f s).reverse := Primrec.list_reverse.to_comp.comp hf
  have hstep' : Computable fun p : σ × γ × β ↦ step (p.1, p.2.2, p.2.1) :=
    hstep.comp (Computable.fst.pair
      ((Computable.snd.comp Computable.snd).pair (Computable.fst.comp Computable.snd)))
  exact (computable_list_foldl hrev hinit hstep').of_eq fun _ ↦ List.foldl_reverse

lemma computable_list_map' {σ β γ : Type*}
    [Primcodable σ] [Primcodable β] [Primcodable γ]
    {f : σ → List β} {g : σ × β → γ} (hf : Computable f) (hg : Computable g) :
    Computable fun s ↦ (f s).map (fun b ↦ g (s, b)) := by
  have hstep : Computable fun q : σ × β × List γ ↦ g (q.1, q.2.1) :: q.2.2 :=
    Primrec.list_cons.to_comp.comp
      (hg.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))
      (Computable.snd.comp Computable.snd)
  refine (computable_list_foldr hf (Computable.const []) hstep).of_eq fun s ↦ ?_
  induction f s with
  | nil => rfl
  | cons b bs ih => simp [ih]

lemma computable_list_all {σ β : Type*} [Primcodable σ] [Primcodable β]
    {f : σ → List β} {p : σ × β → Bool} (hf : Computable f) (hp : Computable p) :
    Computable fun s ↦ (f s).all (fun b ↦ p (s, b)) := by
  have hstep : Computable fun q : σ × β × Bool ↦ p (q.1, q.2.1) && q.2.2 :=
    Primrec.and.to_comp.comp
      (hp.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))
      (Computable.snd.comp Computable.snd)
  refine (computable_list_foldr hf (Computable.const true) hstep).of_eq fun s ↦ ?_
  induction f s with
  | nil => rfl
  | cons b bs ih => simp [ih]

lemma computable_list_any {σ β : Type*} [Primcodable σ] [Primcodable β]
    {f : σ → List β} {p : σ × β → Bool} (hf : Computable f) (hp : Computable p) :
    Computable fun s ↦ (f s).any (fun b ↦ p (s, b)) := by
  have hstep : Computable fun q : σ × β × Bool ↦ p (q.1, q.2.1) || q.2.2 :=
    Primrec.or.to_comp.comp
      (hp.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))
      (Computable.snd.comp Computable.snd)
  refine (computable_list_foldr hf (Computable.const false) hstep).of_eq fun s ↦ ?_
  induction f s with
  | nil => rfl
  | cons b bs ih => simp [ih]

lemma computable_list_filter {σ β : Type*} [Primcodable σ] [Primcodable β]
    {f : σ → List β} {p : σ × β → Bool} (hf : Computable f) (hp : Computable p) :
    Computable fun s ↦ (f s).filter (fun b ↦ p (s, b)) := by
  have hstep : Computable fun q : σ × β × List β ↦
      bif p (q.1, q.2.1) then q.2.1 :: q.2.2 else q.2.2 :=
    Computable.cond (hp.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))
      (Primrec.list_cons.to_comp.comp (Computable.fst.comp Computable.snd)
        (Computable.snd.comp Computable.snd))
      (Computable.snd.comp Computable.snd)
  refine (computable_list_foldr hf (Computable.const []) hstep).of_eq fun s ↦ ?_
  induction f s with
  | nil => rfl
  | cons b bs ih => simp only [List.foldr_cons, List.filter_cons, ih]; cases p (s, b) <;> rfl

lemma computable_list_flatMap {σ β γ : Type*}
    [Primcodable σ] [Primcodable β] [Primcodable γ]
    {f : σ → List β} {g : σ × β → List γ} (hf : Computable f) (hg : Computable g) :
    Computable fun s ↦ (f s).flatMap (fun b ↦ g (s, b)) := by
  have hstep : Computable fun q : σ × β × List γ ↦ g (q.1, q.2.1) ++ q.2.2 :=
    Primrec.list_append.to_comp.comp
      (hg.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))
      (Computable.snd.comp Computable.snd)
  refine (computable_list_foldr hf (Computable.const []) hstep).of_eq fun s ↦ ?_
  induction f s with
  | nil => rfl
  | cons b bs ih => simp [ih]

lemma computable_list_flatten {β : Type*} [Primcodable β] :
    Computable (List.flatten : List (List β) → List β) :=
  (computable_list_flatMap Computable.id Computable.snd).of_eq fun l ↦ by
    induction l with
    | nil => rfl
    | cons x xs _ => simp

lemma computable_option_all {σ β : Type*} [Primcodable σ] [Primcodable β]
    {o : σ → Option β} {p : σ × β → Bool} (ho : Computable o) (hp : Computable p) :
    Computable fun s ↦ (o s).all (fun b ↦ p (s, b)) :=
  (Computable.option_casesOn ho (Computable.const true) hp.to₂).of_eq fun s ↦ by
    cases o s <;> rfl

lemma rePred_and {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : REPred q) : REPred (fun a ↦ p a ∧ q a) := by
  obtain ⟨r₁, hr₁, h₁⟩ := rePred_iff_exists_primrec₂_bool.mp hp
  obtain ⟨r₂, hr₂, h₂⟩ := rePred_iff_exists_primrec₂_bool.mp hq
  refine rePred_iff_exists_primrec₂_bool.mpr
    ⟨fun a w ↦ r₁ a w.unpair.1 && r₂ a w.unpair.2, ?_, fun a ↦ ?_⟩
  · exact (Primrec.and.comp
      (hr₁.comp Primrec.fst (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
      (hr₂.comp Primrec.fst (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))).to₂
  · rw [h₁, h₂]; simp only [Bool.and_eq_true]
    exact ⟨fun ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩ ↦ ⟨Nat.pair w₁ w₂, by simpa using ⟨hw₁, hw₂⟩⟩,
      fun ⟨w, hw₁, hw₂⟩ ↦ ⟨⟨w.unpair.1, hw₁⟩, ⟨w.unpair.2, hw₂⟩⟩⟩

lemma rePred_or {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : REPred q) : REPred (fun a ↦ p a ∨ q a) := by
  obtain ⟨r₁, hr₁, h₁⟩ := rePred_iff_exists_primrec₂_bool.mp hp
  obtain ⟨r₂, hr₂, h₂⟩ := rePred_iff_exists_primrec₂_bool.mp hq
  refine rePred_iff_exists_primrec₂_bool.mpr
    ⟨fun a w ↦ r₁ a w || r₂ a w, (Primrec.or.comp hr₁ hr₂).to₂, fun a ↦ ?_⟩
  rw [h₁, h₂]; simp only [Bool.or_eq_true, exists_or]

lemma rePred_exists {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → β → Prop} (hp : REPred fun x : α × β ↦ p x.1 x.2) :
    REPred (fun a ↦ ∃ b : β, p a b) := by
  obtain ⟨r, hr, h⟩ := rePred_iff_exists_primrec₂_bool.mp hp
  have hdec : Computable fun x : α × ℕ ↦ (Encodable.decode x.2.unpair.1 : Option β) :=
    Primrec.decode.to_comp.comp
      (Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp Computable.snd))
  have hrpred : ComputablePred fun y : (α × ℕ) × β ↦
      r (y.1.1, y.2) y.1.2.unpair.2 = true :=
    computablePred_eq
      (hr.to_comp.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)
        (Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp
          (Computable.snd.comp Computable.fst))))
      (Computable.const true)
  let Q (a : α) (n : ℕ) : Prop := ∃ b : β, Encodable.decode n.unpair.1 = some b ∧
    r (a, b) n.unpair.2 = true
  have hQ : ComputablePred fun x : α × ℕ ↦ Q x.1 x.2 :=
    ComputablePred.exists_eq_some_and hdec hrpred
  refine (ComputablePred.rePred_exists (p := Q) hQ).of_eq fun a ↦ ⟨?_, ?_⟩
  · rintro ⟨n, b, -, hrb⟩; exact ⟨b, (h (a, b)).mpr ⟨n.unpair.2, hrb⟩⟩
  · rintro ⟨b, hb⟩
    obtain ⟨w, hw⟩ := (h (a, b)).mp hb
    exact ⟨Nat.pair (Encodable.encode b) w, b, by simp, by simpa using hw⟩

private def checkListAt {α β : Type*} (r : α × β → ℕ → Bool)
    (q : (α × List β) × List ℕ) (i : ℕ) : Bool :=
  (q.1.2[i]?.map fun b ↦ (q.2[i]?.map fun w ↦ r (q.1.1, b) w).getD false).getD false

private lemma computable_checkListAt {α β : Type*} [Primcodable α] [Primcodable β]
    {r : α × β → ℕ → Bool} (hr : Primrec₂ r) :
    Computable fun u : ((α × List β) × List ℕ) × ℕ ↦ checkListAt r u.1 u.2 := by
  let U := ((α × List β) × List ℕ) × ℕ
  have hrBase : Computable fun q : (α × β) × ℕ ↦ r q.1 q.2 := hr.to_comp
  have hrArg : Computable fun p : (U × β) × ℕ ↦ ((p.1.1.1.1.1, p.1.2), p.2) :=
    ((Computable.fst.comp (Computable.fst.comp
      (Computable.fst.comp (Computable.fst.comp Computable.fst)))).pair
      (Computable.snd.comp Computable.fst)).pair Computable.snd
  have hrComp : Computable fun p : (U × β) × ℕ ↦ r (p.1.1.1.1.1, p.1.2) p.2 :=
    (hrBase.comp hrArg).of_eq fun _ ↦ rfl
  have hu : Computable fun z : U × β ↦ z.1 := Computable.fst
  have hu1 : Computable fun z : U × β ↦ z.1.1 := Computable.fst.comp hu
  have hws : Computable fun z : U × β ↦ z.1.1.2 := Computable.snd.comp hu1
  have hidx : Computable fun z : U × β ↦ z.1.2 := Computable.snd.comp hu
  have hgetWs : Computable fun z : U × β ↦ z.1.1.2[z.1.2]? :=
    (Computable.list_getElem?.comp hws hidx).of_eq fun _ ↦ rfl
  have hmapWs : Computable fun z : U × β ↦ z.1.1.2[z.1.2]?.map fun w ↦ r (z.1.1.1.1, z.2) w :=
    (Computable.option_map hgetWs hrComp.to₂).of_eq fun _ ↦ rfl
  have hinner : Computable fun z : U × β ↦
      (z.1.1.2[z.1.2]?.map fun w ↦ r (z.1.1.1.1, z.2) w).getD false :=
    (Computable.option_getD hmapWs (Computable.const false)).of_eq fun _ ↦ rfl
  have hbsU : Computable fun u : U ↦ u.1.1.2 :=
    Computable.snd.comp (Computable.fst.comp (Computable.fst (α := (α × List β) × List ℕ) (β := ℕ)))
  have hidxU : Computable fun u : U ↦ u.2 := Computable.snd
  have hgetB : Computable fun u : U ↦ u.1.1.2[u.2]? :=
    (Computable.list_getElem?.comp hbsU hidxU).of_eq fun _ ↦ rfl
  have hmapB : Computable fun u : U ↦
      u.1.1.2[u.2]?.map fun b ↦ (u.1.2[u.2]?.map fun w ↦ r (u.1.1.1, b) w).getD false :=
    (Computable.option_map hgetB hinner.to₂).of_eq fun _ ↦ rfl
  exact (Computable.option_getD hmapB (Computable.const false)).of_eq fun _ ↦ rfl

lemma rePred_forall_mem_list {α β : Type*} [Primcodable α] [Primcodable β]
    {P : α × β → Prop} (hP : REPred P) :
    REPred fun p : α × List β ↦ ∀ b ∈ p.2, P (p.1, b) := by
  obtain ⟨r, hr, hspec⟩ := rePred_iff_exists_primrec₂_bool.mp hP
  have hrange : Computable fun q : (α × List β) × List ℕ ↦ List.range q.1.2.length :=
    (Primrec.list_range.to_comp.comp
      (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.fst))).of_eq fun _ ↦ rfl
  have hall : Computable fun q : (α × List β) × List ℕ ↦
      (List.range q.1.2.length).all (fun i ↦ checkListAt r q i) :=
    (computable_list_all hrange (computable_checkListAt hr)).of_eq fun _ ↦ rfl
  have hpred : ComputablePred fun q : (α × List β) × List ℕ ↦
      (List.range q.1.2.length).all (fun i ↦ checkListAt r q i) = true :=
    computablePred_eq hall (Computable.const true)
  have hexists := rePred_exists (p := fun p ws ↦
    (List.range p.2.length).all (fun i ↦ checkListAt r (p, ws) i) = true) hpred.to_re
  refine hexists.of_eq ?_
  rintro ⟨a, bs⟩
  refine ⟨fun ⟨ws, hws⟩ b hb ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
    have hci : checkListAt r ((a, bs), ws) i = true :=
      (List.all_eq_true.mp hws) i (List.mem_range.mpr hi)
    simp only [checkListAt, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some] at hci
    cases hwi : ws[i]? with
    | none => simp [hwi] at hci
    | some w => simp only [hwi, Option.map_some, Option.getD_some] at hci
                exact (hspec (a, bs[i])).mpr ⟨w, hci⟩
  · classical
    let wOf (b : β) : ℕ := if hb : P (a, b) then Classical.choose ((hspec (a, b)).mp hb) else 0
    refine ⟨bs.map wOf, List.all_eq_true.mpr fun i hi ↦ ?_⟩
    have hilt : i < bs.length := List.mem_range.mp hi
    have hbi : P (a, bs[i]) := h bs[i] (List.getElem_mem hilt)
    have hw : r (a, bs[i]) (wOf bs[i]) = true := by
      dsimp only [wOf]; split_ifs; exact Classical.choose_spec ((hspec (a, bs[i])).mp hbi)
    simp [checkListAt, hilt, hw]

end ComputabilityCombinators

/-! ### 2. Rational open and closed boxes on product spaces `α → ℝ` -/

section RationalBoxes

/-- A single coordinate rational open-interval constraint `(a, lo, hi)` on `α → ℝ`, representing
`lo < x a` (when `lo = some l`) and `x a < hi` (when `hi = some u`). -/
abbrev RatBound (α : Type*) : Type _ := α × Option ℚ × Option ℚ

/-- A rational open box on `α → ℝ`, represented as a finite list of coordinate constraints. -/
abbrev RatBox (α : Type*) : Type _ := List (RatBound α)

/-- Satisfaction of a single rational coordinate bound `b` by a point `x : α → ℝ`. -/
def evalRatBound {α : Type*} (x : α → ℝ) (b : RatBound α) : Prop :=
  (∀ lo ∈ b.2.1, (lo : ℝ) < x b.1) ∧ (∀ hi ∈ b.2.2, x b.1 < (hi : ℝ))

/-- Definitional unfolding of `evalRatBound`. -/
theorem evalRatBound_def {α : Type*} (x : α → ℝ) (b : RatBound α) :
    evalRatBound x b =
      ((∀ lo ∈ b.2.1, (lo : ℝ) < x b.1) ∧ (∀ hi ∈ b.2.2, x b.1 < (hi : ℝ))) := by rfl

@[grind =]
theorem evalRatBound_iff {α : Type*} {x : α → ℝ} {b : RatBound α} :
    evalRatBound x b ↔
      (∀ lo ∈ b.2.1, (lo : ℝ) < x b.1) ∧ (∀ hi ∈ b.2.2, x b.1 < (hi : ℝ)) := by rfl

@[simp]
theorem evalRatBound_mk {α : Type*} (x : α → ℝ) (a : α) (lo hi : Option ℚ) :
    evalRatBound x (a, lo, hi) ↔
      (∀ l ∈ lo, (l : ℝ) < x a) ∧ (∀ u ∈ hi, x a < (u : ℝ)) := by rfl

/-- Closed coordinate bound `lo ≤ x a ∧ x a ≤ hi`. -/
def evalClosedRatBound {α : Type*} (x : α → ℝ) (b : RatBound α) : Prop :=
  (∀ lo ∈ b.2.1, (lo : ℝ) ≤ x b.1) ∧ (∀ hi ∈ b.2.2, x b.1 ≤ (hi : ℝ))

/-- Definitional unfolding of `evalClosedRatBound`. -/
theorem evalClosedRatBound_def {α : Type*} (x : α → ℝ) (b : RatBound α) :
    evalClosedRatBound x b =
      ((∀ lo ∈ b.2.1, (lo : ℝ) ≤ x b.1) ∧ (∀ hi ∈ b.2.2, x b.1 ≤ (hi : ℝ))) := by rfl

@[grind =]
theorem evalClosedRatBound_iff {α : Type*} {x : α → ℝ} {b : RatBound α} :
    evalClosedRatBound x b ↔
      (∀ lo ∈ b.2.1, (lo : ℝ) ≤ x b.1) ∧ (∀ hi ∈ b.2.2, x b.1 ≤ (hi : ℝ)) := by rfl

@[simp]
theorem evalClosedRatBound_mk {α : Type*} (x : α → ℝ) (a : α) (lo hi : Option ℚ) :
    evalClosedRatBound x (a, lo, hi) ↔
      (∀ l ∈ lo, (l : ℝ) ≤ x a) ∧ (∀ u ∈ hi, x a ≤ (u : ℝ)) := by rfl

/-- Strict satisfaction of a coordinate bound implies closed satisfaction. -/
theorem evalRatBound.to_closed {α : Type*} {x : α → ℝ} {b : RatBound α}
    (h : evalRatBound x b) : evalClosedRatBound x b := by
  rw [evalRatBound_iff] at h
  rw [evalClosedRatBound_iff]
  exact ⟨fun l hl ↦ (h.1 l hl).le, fun u hu ↦ (h.2 u hu).le⟩

/-- Every single rational coordinate bound defines an open set in the product topology on
`α → ℝ`. -/
theorem isOpen_setOf_evalRatBound {α : Type*} (b : RatBound α) :
    IsOpen {x : α → ℝ | evalRatBound x b} := by
  have heq : {x : α → ℝ | evalRatBound x b} =
      {x : α → ℝ | ∀ lo ∈ b.2.1, (lo : ℝ) < x b.1} ∩
        {x : α → ℝ | ∀ hi ∈ b.2.2, x b.1 < (hi : ℝ)} := by
    ext x; simp [evalRatBound_iff]
  rw [heq]
  have hlo : IsOpen {x : α → ℝ | ∀ lo ∈ b.2.1, (lo : ℝ) < x b.1} := by
    cases b.2.1 with
    | none => simp
    | some lo =>
      have h' : {x : α → ℝ | ∀ l ∈ some lo, (l : ℝ) < x b.1} =
          (fun x : α → ℝ ↦ x b.1) ⁻¹' Set.Ioi (lo : ℝ) := by ext x; simp
      rw [h']; exact isOpen_Ioi.preimage (continuous_apply b.1)
  have hhi : IsOpen {x : α → ℝ | ∀ hi ∈ b.2.2, x b.1 < (hi : ℝ)} := by
    cases b.2.2 with
    | none => simp
    | some hi =>
      have h' : {x : α → ℝ | ∀ u ∈ some hi, x b.1 < (u : ℝ)} =
          (fun x : α → ℝ ↦ x b.1) ⁻¹' Set.Iio (hi : ℝ) := by ext x; simp
      rw [h']; exact isOpen_Iio.preimage (continuous_apply b.1)
  exact hlo.inter hhi

/-- Satisfaction of a rational open box `B : RatBox α` by a point `x : α → ℝ`. -/
def evalRatBox {α : Type*} (x : α → ℝ) (B : RatBox α) : Prop :=
  ∀ b ∈ B, evalRatBound x b

/-- Definitional unfolding of `evalRatBox`. -/
theorem evalRatBox_def {α : Type*} (x : α → ℝ) (B : RatBox α) :
    evalRatBox x B = ∀ b ∈ B, evalRatBound x b := by rfl

@[grind =]
theorem evalRatBox_iff {α : Type*} {x : α → ℝ} {B : RatBox α} :
    evalRatBox x B ↔ ∀ b ∈ B, evalRatBound x b := by rfl

@[simp]
theorem evalRatBox_nil {α : Type*} (x : α → ℝ) : evalRatBox x ([] : RatBox α) := by
  rw [evalRatBox_iff]; exact fun _ h ↦ nomatch h

@[simp, grind =]
theorem evalRatBox_cons {α : Type*} (x : α → ℝ) (b : RatBound α) (B : RatBox α) :
    evalRatBox x (b :: B) ↔ evalRatBound x b ∧ evalRatBox x B := by
  rw [evalRatBox_iff, evalRatBox_iff, List.forall_mem_cons]

@[simp, grind =]
theorem evalRatBox_append {α : Type*} (x : α → ℝ) (B₁ B₂ : RatBox α) :
    evalRatBox x (B₁ ++ B₂) ↔ evalRatBox x B₁ ∧ evalRatBox x B₂ := by
  rw [evalRatBox_iff, evalRatBox_iff, evalRatBox_iff, List.forall_mem_append]

@[simp, grind =]
theorem evalRatBox_flatten {α : Type*} (x : α → ℝ) (Bs : List (RatBox α)) :
    evalRatBox x Bs.flatten ↔ ∀ B ∈ Bs, evalRatBox x B := by
  induction Bs with
  | nil => simp
  | cons B Bs ih => rw [List.flatten_cons, evalRatBox_append, ih, List.forall_mem_cons]

/-- Closed box satisfaction of `B : RatBox α`. -/
def evalClosedRatBox {α : Type*} (x : α → ℝ) (B : RatBox α) : Prop :=
  ∀ b ∈ B, evalClosedRatBound x b

/-- Definitional unfolding of `evalClosedRatBox`. -/
theorem evalClosedRatBox_def {α : Type*} (x : α → ℝ) (B : RatBox α) :
    evalClosedRatBox x B = ∀ b ∈ B, evalClosedRatBound x b := by rfl

@[grind =]
theorem evalClosedRatBox_iff {α : Type*} {x : α → ℝ} {B : RatBox α} :
    evalClosedRatBox x B ↔ ∀ b ∈ B, evalClosedRatBound x b := by rfl

@[simp]
theorem evalClosedRatBox_nil {α : Type*} (x : α → ℝ) : evalClosedRatBox x ([] : RatBox α) := by
  rw [evalClosedRatBox_iff]; exact fun _ h ↦ nomatch h

@[simp, grind =]
theorem evalClosedRatBox_cons {α : Type*} (x : α → ℝ) (b : RatBound α) (B : RatBox α) :
    evalClosedRatBox x (b :: B) ↔ evalClosedRatBound x b ∧ evalClosedRatBox x B := by
  rw [evalClosedRatBox_iff, evalClosedRatBox_iff, List.forall_mem_cons]

/-- Open box satisfaction implies closed box satisfaction. -/
theorem evalRatBox.to_closed {α : Type*} {x : α → ℝ} {B : RatBox α}
    (h : evalRatBox x B) : evalClosedRatBox x B :=
  fun b hb ↦ (h b hb).to_closed

/-- Finite open-box decomposition of the complement of a closed rational box `B`. -/
def complBoxes {α : Type*} (B : RatBox α) : List (RatBox α) :=
  B.flatMap fun b ↦
    (b.2.1.toList.map fun lo ↦ [(b.1, none, some lo)]) ++
      (b.2.2.toList.map fun hi ↦ [(b.1, some hi, none)])

/-- Definitional unfolding of `complBoxes`. -/
theorem complBoxes_def {α : Type*} (B : RatBox α) :
    complBoxes B = B.flatMap fun b ↦
      (b.2.1.toList.map fun lo ↦ [(b.1, none, some lo)]) ++
        (b.2.2.toList.map fun hi ↦ [(b.1, some hi, none)]) := by rfl

/-- `complBoxes B` is computable as a function of `B : RatBox α`. -/
theorem computable_complBoxes {α : Type*} [Primcodable α] :
    Computable (complBoxes : RatBox α → List (RatBox α)) := by
  have hoptList : Computable (Option.toList : Option ℚ → List ℚ) :=
    (Computable.option_casesOn Computable.id (Computable.const [])
      (Primrec.list_cons.to_comp.comp Computable.snd (Computable.const [])).to₂).of_eq
      fun o ↦ by cases o <;> rfl
  have hloMap : Computable fun p : RatBound α × ℚ ↦ ([(p.1.1, none, some p.2)] : RatBox α) :=
    Primrec.list_cons.to_comp.comp
      ((Computable.fst.comp Computable.fst).pair
        ((Computable.const none).pair (Primrec.option_some.to_comp.comp Computable.snd)))
      (Computable.const [])
  have hhiMap : Computable fun p : RatBound α × ℚ ↦ ([(p.1.1, some p.2, none)] : RatBox α) :=
    Primrec.list_cons.to_comp.comp
      ((Computable.fst.comp Computable.fst).pair
        ((Primrec.option_some.to_comp.comp Computable.snd).pair (Computable.const none)))
      (Computable.const [])
  have hlo : Computable fun q : RatBox α × RatBound α ↦
      q.2.2.1.toList.map fun lo ↦ ([(q.2.1, none, some lo)] : RatBox α) :=
    computable_list_map' (hoptList.comp (Computable.fst.comp (Computable.snd.comp Computable.snd)))
      (hloMap.comp ((Computable.snd.comp Computable.fst).pair Computable.snd))
  have hhi : Computable fun q : RatBox α × RatBound α ↦
      q.2.2.2.toList.map fun hi ↦ ([(q.2.1, some hi, none)] : RatBox α) :=
    computable_list_map' (hoptList.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
      (hhiMap.comp ((Computable.snd.comp Computable.fst).pair Computable.snd))
  exact computable_list_flatMap Computable.id (Primrec.list_append.to_comp.comp hlo hhi)

/-- The union of the open boxes in `complBoxes B` is the exact complement of
`{x | evalClosedRatBox x B}`. -/
theorem not_evalClosedRatBox_iff {α : Type*} {x : α → ℝ} {B : RatBox α} :
    ¬ evalClosedRatBox x B ↔ ∃ C ∈ complBoxes B, evalRatBox x C := by
  rw [evalClosedRatBox_iff, complBoxes_def]
  push Not
  simp only [List.mem_flatMap, List.mem_append, List.mem_map, Option.mem_toList]
  refine ⟨?_, ?_⟩
  · rintro ⟨b, hb, hnot⟩
    rw [evalClosedRatBound_iff, not_and_or] at hnot
    push Not at hnot
    rcases hnot with ⟨lo, hlo, hlt⟩ | ⟨hi, hhi, hgt⟩
    · refine ⟨[(b.1, none, some lo)], ⟨b, hb, Or.inl ⟨lo, hlo, rfl⟩⟩, ?_⟩
      simp [hlt]
    · refine ⟨[(b.1, some hi, none)], ⟨b, hb, Or.inr ⟨hi, hhi, rfl⟩⟩, ?_⟩
      simp [hgt]
  · rintro ⟨C, ⟨b, hb, ⟨lo, hlo, rfl⟩ | ⟨hi, hhi, rfl⟩⟩, heval⟩
    · refine ⟨b, hb, fun hcb ↦ ?_⟩
      simp only [evalRatBox_cons, evalRatBox_nil, and_true, evalRatBound_mk, Option.mem_def,
        Option.some.injEq, reduceCtorEq, IsEmpty.forall_iff, implies_true, true_and] at heval
      exact not_le_of_gt (heval lo rfl) ((evalClosedRatBound_iff.mp hcb).1 lo hlo)
    · refine ⟨b, hb, fun hcb ↦ ?_⟩
      simp only [evalRatBox_cons, evalRatBox_nil, and_true, evalRatBound_mk, Option.mem_def,
        Option.some.injEq, reduceCtorEq, IsEmpty.forall_iff, implies_true, and_true] at heval
      exact not_le_of_gt (heval hi rfl) ((evalClosedRatBound_iff.mp hcb).2 hi hhi)

/-- Antitone monotonicity of `evalRatBox` with respect to constraint-list inclusion. -/
theorem evalRatBox_of_subset {α : Type*} {x : α → ℝ} {B₁ B₂ : RatBox α}
    (hsub : ∀ b ∈ B₁, b ∈ B₂) (h₂ : evalRatBox x B₂) : evalRatBox x B₁ :=
  fun b hb ↦ h₂ b (hsub b hb)

/-- Pushforward of coordinate indices in a rational open box along `f : α → β`. -/
def mapCoordRatBox {α β : Type*} (f : α → β) (B : RatBox α) : RatBox β :=
  B.map fun b ↦ (f b.1, b.2)

/-- Definitional unfolding of `mapCoordRatBox`. -/
theorem mapCoordRatBox_def {α β : Type*} (f : α → β) (B : RatBox α) :
    mapCoordRatBox f B = B.map fun b ↦ (f b.1, b.2) := by rfl

@[simp, grind =]
theorem evalRatBox_mapCoordRatBox {α β : Type*} (f : α → β) (y : β → ℝ) (B : RatBox α) :
    evalRatBox y (mapCoordRatBox f B) ↔ evalRatBox (y ∘ f) B := by
  induction B with
  | nil => simp [mapCoordRatBox_def]
  | cons b B ih =>
    rw [mapCoordRatBox_def, List.map_cons, evalRatBox_cons, ← mapCoordRatBox_def, ih,
      evalRatBox_cons, evalRatBound_iff, evalRatBound_iff]
    rfl

/-- Every rational open box `B : RatBox α` defines an open subset of `α → ℝ` in the product
topology. -/
theorem isOpen_setOf_evalRatBox {α : Type*} (B : RatBox α) :
    IsOpen {x : α → ℝ | evalRatBox x B} := by
  induction B with
  | nil => simp
  | cons b B ih =>
    have heq : {x : α → ℝ | evalRatBox x (b :: B)} =
        {x | evalRatBound x b} ∩ {x | evalRatBox x B} := by
      ext x; exact evalRatBox_cons x b B
    rw [heq]; exact (isOpen_setOf_evalRatBound b).inter ih

/-- **Topological basis theorem for rational open boxes**: for every open set `U : Set (α → ℝ)`
and point `x ∈ U`, there exists `B : RatBox α` containing `x` with `{y | evalRatBox y B} ⊆ U`. -/
theorem exists_ratBox_mem_subset_of_isOpen {α : Type*} {U : Set (α → ℝ)} (hU : IsOpen U)
    {x : α → ℝ} (hx : x ∈ U) :
    ∃ B : RatBox α, evalRatBox x B ∧ {y : α → ℝ | evalRatBox y B} ⊆ U := by
  classical
  have hnhds : U ∈ Filter.pi (fun a : α ↦ 𝓝 (x a)) := by rw [← nhds_pi]; exact hU.mem_nhds hx
  obtain ⟨I, t, ht, hsub⟩ := Filter.mem_pi'.mp hnhds
  have hrat : ∀ a : α, ∃ lo hi : ℚ,
      (lo : ℝ) < x a ∧ x a < (hi : ℝ) ∧ Set.Ioo (lo : ℝ) (hi : ℝ) ⊆ t a := by
    intro a
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (ht a)
    obtain ⟨lo, hlo₁, hlo₂⟩ := exists_rat_btwn (sub_lt_self (x a) hε)
    obtain ⟨hi, hhi₁, hhi₂⟩ := exists_rat_btwn (lt_add_of_pos_right (x a) hε)
    refine ⟨lo, hi, hlo₂, hhi₁, fun r hr ↦ hball ?_⟩
    rw [Real.ball_eq_Ioo]; exact ⟨lt_trans hlo₁ hr.1, lt_trans hr.2 hhi₂⟩
  let loOf (a : α) : ℚ := Classical.choose (hrat a)
  let hiOf (a : α) : ℚ := Classical.choose (Classical.choose_spec (hrat a))
  let B : RatBox α := I.toList.map fun a ↦ (a, some (loOf a), some (hiOf a))
  refine ⟨B, ?_, fun y hy ↦ hsub fun a ha ↦ ?_⟩
  · rw [evalRatBox_iff]; intro b hb
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hb
    have hspec := Classical.choose_spec (Classical.choose_spec (hrat a))
    rw [evalRatBound_mk]
    exact ⟨fun l hl ↦ by cases hl; exact hspec.1, fun u hu ↦ by cases hu; exact hspec.2.1⟩
  · have hmem : (a, some (loOf a), some (hiOf a)) ∈ B :=
      List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩
    have hyb := hy _ hmem
    rw [evalRatBound_mk] at hyb
    have hspec := Classical.choose_spec (Classical.choose_spec (hrat a))
    exact hspec.2.2 ⟨hyb.1 (loOf a) rfl, hyb.2 (hiOf a) rfl⟩

/-- Stronger basis theorem: given an open neighborhood `U` of `x : α → ℝ`, there exists a rational
box `C` whose open interior contains `x` and whose closed closure lies inside `U`. -/
theorem exists_ratBox_closed_subset_of_isOpen {α : Type*} {U : Set (α → ℝ)} (hU : IsOpen U)
    {x : α → ℝ} (hx : x ∈ U) :
    ∃ C : RatBox α, evalRatBox x C ∧ {y : α → ℝ | evalClosedRatBox y C} ⊆ U := by
  classical
  have hnhds : U ∈ Filter.pi (fun a : α ↦ 𝓝 (x a)) := by rw [← nhds_pi]; exact hU.mem_nhds hx
  obtain ⟨I, t, ht, hsub⟩ := Filter.mem_pi'.mp hnhds
  have hrat : ∀ a : α, ∃ lo hi : ℚ,
      (lo : ℝ) < x a ∧ x a < (hi : ℝ) ∧ Set.Icc (lo : ℝ) (hi : ℝ) ⊆ t a := by
    intro a
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (ht a)
    obtain ⟨lo, hlo₁, hlo₂⟩ := exists_rat_btwn (sub_lt_self (x a) (half_pos hε))
    obtain ⟨hi, hhi₁, hhi₂⟩ := exists_rat_btwn (lt_add_of_pos_right (x a) (half_pos hε))
    refine ⟨lo, hi, hlo₂, hhi₁, fun r hr ↦ hball ?_⟩
    rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  let loOf (a : α) : ℚ := Classical.choose (hrat a)
  let hiOf (a : α) : ℚ := Classical.choose (Classical.choose_spec (hrat a))
  let C : RatBox α := I.toList.map fun a ↦ (a, some (loOf a), some (hiOf a))
  refine ⟨C, ?_, fun y hy ↦ hsub fun a ha ↦ ?_⟩
  · rw [evalRatBox_iff]; intro b hb
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hb
    have hspec := Classical.choose_spec (Classical.choose_spec (hrat a))
    rw [evalRatBound_mk]
    exact ⟨fun l hl ↦ by cases hl; exact hspec.1, fun u hu ↦ by cases hu; exact hspec.2.1⟩
  · have hmem : (a, some (loOf a), some (hiOf a)) ∈ C :=
      List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩
    have hyb := hy _ hmem
    rw [evalClosedRatBound_mk] at hyb
    have hspec := Classical.choose_spec (Classical.choose_spec (hrat a))
    exact hspec.2.2 ⟨hyb.1 (loOf a) rfl, hyb.2 (hiOf a) rfl⟩

/-! ### 3. Decidable dyadic Cauchy certification and `REPred` evaluation -/

/-- Decidable dyadic margin test at precision `p : ℕ` for a single coordinate bound `b` using a
rational approximation family `q : α → ℕ → ℚ`. -/
def ratBoundCertAt {α : Type*} (q : α → ℕ → ℚ) (p : ℕ) (b : RatBound α) : Bool :=
  (b.2.1.all fun l ↦ decide (l + (2 : ℚ)⁻¹ ^ p < q b.1 p)) &&
    (b.2.2.all fun u ↦ decide (q b.1 p + (2 : ℚ)⁻¹ ^ p < u))

/-- Definitional unfolding of `ratBoundCertAt`. -/
theorem ratBoundCertAt_def {α : Type*} (q : α → ℕ → ℚ) (p : ℕ) (b : RatBound α) :
    ratBoundCertAt q p b =
      ((b.2.1.all fun l ↦ decide (l + (2 : ℚ)⁻¹ ^ p < q b.1 p)) &&
        (b.2.2.all fun u ↦ decide (q b.1 p + (2 : ℚ)⁻¹ ^ p < u))) := by rfl

/-- Decidable dyadic margin test at precision `p : ℕ` certifying that a Cauchy-approximated point
lies inside the rational open box `B`. -/
def ratBoxCertAt {α : Type*} (q : α → ℕ → ℚ) (p : ℕ) (B : RatBox α) : Bool :=
  B.all (ratBoundCertAt q p)

/-- Definitional unfolding of `ratBoxCertAt`. -/
theorem ratBoxCertAt_def {α : Type*} (q : α → ℕ → ℚ) (p : ℕ) (B : RatBox α) :
    ratBoxCertAt q p B = B.all (ratBoundCertAt q p) := by rfl

@[simp, grind =]
theorem ratBoxCertAt_nil {α : Type*} (q : α → ℕ → ℚ) (p : ℕ) :
    ratBoxCertAt q p ([] : RatBox α) = true := by rfl

@[simp, grind =]
theorem ratBoxCertAt_cons {α : Type*} (q : α → ℕ → ℚ) (p : ℕ) (b : RatBound α) (B : RatBox α) :
    ratBoxCertAt q p (b :: B) = (ratBoundCertAt q p b && ratBoxCertAt q p B) := by rfl

@[simp, grind =]
theorem ratBoxCertAt_append {α : Type*} (q : α → ℕ → ℚ) (p : ℕ) (B₁ B₂ : RatBox α) :
    ratBoxCertAt q p (B₁ ++ B₂) = (ratBoxCertAt q p B₁ && ratBoxCertAt q p B₂) := by
  rw [ratBoxCertAt_def, ratBoxCertAt_def, ratBoxCertAt_def, List.all_append]

private lemma two_zpow_neg_eq_inv_pow (p : ℕ) : (2 : ℝ) ^ (-(p : ℤ)) = (2 : ℝ)⁻¹ ^ p := by
  rw [zpow_neg, zpow_natCast, inv_pow]

/-- Soundness of `ratBoundCertAt`: if `|x a - q a p| ≤ 2 ^ (-p)`, a `true` certificate at
precision `p` implies `evalRatBound x b`. -/
theorem evalRatBound_of_ratBoundCertAt {α : Type*} {x : α → ℝ} {q : α → ℕ → ℚ}
    (hq : ∀ (a : α) (p : ℕ), |x a - (q a p : ℝ)| ≤ (2 : ℝ) ^ (-(p : ℤ)))
    {p : ℕ} {b : RatBound α} (hcert : ratBoundCertAt q p b = true) :
    evalRatBound x b := by
  rw [ratBoundCertAt_def, Bool.and_eq_true] at hcert
  simp only [Option.all_eq_true, decide_eq_true_eq] at hcert
  have herr := hq b.1 p
  rw [two_zpow_neg_eq_inv_pow, abs_le] at herr
  rw [evalRatBound_iff]
  refine ⟨fun lo hlo ↦ ?_, fun hi hhi ↦ ?_⟩
  · have hlt : ((lo + (2 : ℚ)⁻¹ ^ p : ℚ) : ℝ) < (q b.1 p : ℝ) :=
      Rat.cast_lt.mpr (hcert.1 lo hlo)
    push_cast at hlt; linarith
  · have hlt : ((q b.1 p + (2 : ℚ)⁻¹ ^ p : ℚ) : ℝ) < (hi : ℝ) :=
      Rat.cast_lt.mpr (hcert.2 hi hhi)
    push_cast at hlt; linarith

/-- Eventual completeness of `ratBoundCertAt`: if `|x a - q a p| ≤ 2 ^ (-p)` and
`evalRatBound x b` holds, then `ratBoundCertAt q p b = true` for all sufficiently large `p`. -/
theorem eventually_ratBoundCertAt_eq_true {α : Type*} {x : α → ℝ} {q : α → ℕ → ℚ}
    (hq : ∀ (a : α) (p : ℕ), |x a - (q a p : ℝ)| ≤ (2 : ℝ) ^ (-(p : ℤ)))
    {b : RatBound α} (hb : evalRatBound x b) :
    ∀ᶠ p in Filter.atTop, ratBoundCertAt q p b = true := by
  rw [evalRatBound_iff] at hb
  have htend : Filter.Tendsto (fun p : ℕ ↦ (2 : ℝ)⁻¹ ^ p) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hlo : ∀ᶠ p in Filter.atTop,
      (b.2.1.all fun l ↦ decide (l + (2 : ℚ)⁻¹ ^ p < q b.1 p)) = true := by
    cases hopt : b.2.1 with
    | none => simp
    | some l =>
      have hxl : 0 < (x b.1 - (l : ℝ)) / 2 := by
        have := hb.1 l (by simp [hopt]); linarith
      filter_upwards [htend.eventually (gt_mem_nhds hxl)] with p hp
      simp only [Option.all_some, decide_eq_true_eq]
      have herr := hq b.1 p
      rw [two_zpow_neg_eq_inv_pow, abs_le] at herr
      have hreal : ((l + (2 : ℚ)⁻¹ ^ p : ℚ) : ℝ) < (q b.1 p : ℝ) := by push_cast; linarith
      exact Rat.cast_lt.mp hreal
  have hhi : ∀ᶠ p in Filter.atTop,
      (b.2.2.all fun u ↦ decide (q b.1 p + (2 : ℚ)⁻¹ ^ p < u)) = true := by
    cases hopt : b.2.2 with
    | none => simp
    | some u =>
      have hxu : 0 < ((u : ℝ) - x b.1) / 2 := by
        have := hb.2 u (by simp [hopt]); linarith
      filter_upwards [htend.eventually (gt_mem_nhds hxu)] with p hp
      simp only [Option.all_some, decide_eq_true_eq]
      have herr := hq b.1 p
      rw [two_zpow_neg_eq_inv_pow, abs_le] at herr
      have hreal : ((q b.1 p + (2 : ℚ)⁻¹ ^ p : ℚ) : ℝ) < (u : ℝ) := by push_cast; linarith
      exact Rat.cast_lt.mp hreal
  filter_upwards [hlo, hhi] with p hp₁ hp₂
  rw [ratBoundCertAt_def, hp₁, hp₂]; rfl

/-- Soundness of `ratBoxCertAt`: a `true` certificate at any precision `p` implies
`evalRatBox x B`. -/
theorem evalRatBox_of_ratBoxCertAt {α : Type*} {x : α → ℝ} {q : α → ℕ → ℚ}
    (hq : ∀ (a : α) (p : ℕ), |x a - (q a p : ℝ)| ≤ (2 : ℝ) ^ (-(p : ℤ)))
    {p : ℕ} {B : RatBox α} (hcert : ratBoxCertAt q p B = true) :
    evalRatBox x B := by
  rw [ratBoxCertAt_def, List.all_eq_true] at hcert
  rw [evalRatBox_iff]
  exact fun b hb ↦ evalRatBound_of_ratBoundCertAt hq (hcert b hb)

/-- Eventual completeness of `ratBoxCertAt`: if `evalRatBox x B` holds, `ratBoxCertAt q p B = true`
holds for all sufficiently large `p : ℕ`. -/
theorem eventually_ratBoxCertAt_eq_true {α : Type*} {x : α → ℝ} {q : α → ℕ → ℚ}
    (hq : ∀ (a : α) (p : ℕ), |x a - (q a p : ℝ)| ≤ (2 : ℝ) ^ (-(p : ℤ)))
    {B : RatBox α} (hB : evalRatBox x B) :
    ∀ᶠ p in Filter.atTop, ratBoxCertAt q p B = true := by
  induction B with
  | nil => simp
  | cons b B ih =>
    rw [evalRatBox_cons] at hB
    filter_upwards [eventually_ratBoundCertAt_eq_true hq hB.1, ih hB.2] with p hp₁ hp₂
    simp [hp₁, hp₂]

/-- **Cauchy-approximation witnessability of rational open boxes**: under the dyadic modulus bound
`|x a - q a p| ≤ 2 ^ (-p)`, `x` lies in the rational open box `B` if and only if
`ratBoxCertAt q p B = true` at some precision `p : ℕ`. -/
theorem evalRatBox_iff_exists_ratBoxCertAt {α : Type*} {x : α → ℝ} {q : α → ℕ → ℚ}
    (hq : ∀ (a : α) (p : ℕ), |x a - (q a p : ℝ)| ≤ (2 : ℝ) ^ (-(p : ℤ)))
    (B : RatBox α) :
    evalRatBox x B ↔ ∃ p : ℕ, ratBoxCertAt q p B = true :=
  ⟨fun hB ↦ (eventually_ratBoxCertAt_eq_true hq hB).exists,
    fun ⟨_, hp⟩ ↦ evalRatBox_of_ratBoxCertAt hq hp⟩

private lemma computable_ratBoundLoCert {σ α : Type*} [Primcodable σ] [Primcodable α]
    {q : σ → α → ℕ → ℚ} (hq : Computable fun z : σ × α × ℕ ↦ q z.1 z.2.1 z.2.2) :
    Computable fun z : (σ × ℕ) × RatBound α ↦
      z.2.2.1.all fun l ↦ decide (l + (2 : ℚ)⁻¹ ^ z.1.2 < q z.1.1 z.2.1 z.1.2) := by
  have hpIdx : Computable fun z : (σ × ℕ) × RatBound α ↦ z.1.2 :=
    Computable.snd.comp Computable.fst
  have herr0 := computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹) hpIdx
  have herr : Computable fun z : (σ × ℕ) × RatBound α ↦ (2 : ℚ)⁻¹ ^ z.1.2 :=
    herr0.of_eq fun _ ↦ rfl
  have hidx : Computable fun z : (σ × ℕ) × RatBound α ↦ (z.1.1, z.2.1, z.1.2) :=
    (Computable.fst.comp Computable.fst).pair
      ((Computable.fst.comp Computable.snd).pair (Computable.snd.comp Computable.fst))
  have hqval0 := hq.comp hidx
  have hqval : Computable fun z : (σ × ℕ) × RatBound α ↦ q z.1.1 z.2.1 z.1.2 :=
    hqval0.of_eq fun _ ↦ rfl
  have hopt : Computable fun z : (σ × ℕ) × RatBound α ↦ z.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hfst : Computable fun p : ((σ × ℕ) × RatBound α) × ℚ ↦ p.1 := Computable.fst
  have hsnd : Computable fun p : ((σ × ℕ) × RatBound α) × ℚ ↦ p.2 := Computable.snd
  have herr'0 := herr.comp hfst
  have herr' : Computable fun p : ((σ × ℕ) × RatBound α) × ℚ ↦ (2 : ℚ)⁻¹ ^ p.1.1.2 :=
    herr'0.of_eq fun _ ↦ rfl
  have hq'0 := hqval.comp hfst
  have hq' : Computable fun p : ((σ × ℕ) × RatBound α) × ℚ ↦ q p.1.1.1 p.1.2.1 p.1.1.2 :=
    hq'0.of_eq fun _ ↦ rfl
  have hsum0 := computable_rat_add.comp hsnd herr'
  have hsum : Computable fun p : ((σ × ℕ) × RatBound α) × ℚ ↦ p.2 + (2 : ℚ)⁻¹ ^ p.1.1.2 :=
    hsum0.of_eq fun _ ↦ rfl
  have hlt0 := computable_rat_lt_bool hsum hq'
  have hlt : Computable fun p : ((σ × ℕ) × RatBound α) × ℚ ↦
      decide (p.2 + (2 : ℚ)⁻¹ ^ p.1.1.2 < q p.1.1.1 p.1.2.1 p.1.1.2) :=
    hlt0.of_eq fun _ ↦ rfl
  have hres0 := computable_option_all hopt hlt
  exact hres0.of_eq fun _ ↦ rfl

private lemma computable_ratBoundHiCert {σ α : Type*} [Primcodable σ] [Primcodable α]
    {q : σ → α → ℕ → ℚ} (hq : Computable fun z : σ × α × ℕ ↦ q z.1 z.2.1 z.2.2) :
    Computable fun z : (σ × ℕ) × RatBound α ↦
      z.2.2.2.all fun u ↦ decide (q z.1.1 z.2.1 z.1.2 + (2 : ℚ)⁻¹ ^ z.1.2 < u) := by
  have hpIdx : Computable fun z : (σ × ℕ) × RatBound α ↦ z.1.2 :=
    Computable.snd.comp Computable.fst
  have herr0 := computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹) hpIdx
  have herr : Computable fun z : (σ × ℕ) × RatBound α ↦ (2 : ℚ)⁻¹ ^ z.1.2 :=
    herr0.of_eq fun _ ↦ rfl
  have hidx : Computable fun z : (σ × ℕ) × RatBound α ↦ (z.1.1, z.2.1, z.1.2) :=
    (Computable.fst.comp Computable.fst).pair
      ((Computable.fst.comp Computable.snd).pair (Computable.snd.comp Computable.fst))
  have hqval0 := hq.comp hidx
  have hqval : Computable fun z : (σ × ℕ) × RatBound α ↦ q z.1.1 z.2.1 z.1.2 :=
    hqval0.of_eq fun _ ↦ rfl
  have hopt : Computable fun z : (σ × ℕ) × RatBound α ↦ z.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hfst : Computable fun p : ((σ × ℕ) × RatBound α) × ℚ ↦ p.1 := Computable.fst
  have hsnd : Computable fun p : ((σ × ℕ) × RatBound α) × ℚ ↦ p.2 := Computable.snd
  have herr'0 := herr.comp hfst
  have herr' : Computable fun p : ((σ × ℕ) × RatBound α) × ℚ ↦ (2 : ℚ)⁻¹ ^ p.1.1.2 :=
    herr'0.of_eq fun _ ↦ rfl
  have hq'0 := hqval.comp hfst
  have hq' : Computable fun p : ((σ × ℕ) × RatBound α) × ℚ ↦ q p.1.1.1 p.1.2.1 p.1.1.2 :=
    hq'0.of_eq fun _ ↦ rfl
  have hsum0 := computable_rat_add.comp hq' herr'
  have hsum : Computable fun p : ((σ × ℕ) × RatBound α) × ℚ ↦
      q p.1.1.1 p.1.2.1 p.1.1.2 + (2 : ℚ)⁻¹ ^ p.1.1.2 :=
    hsum0.of_eq fun _ ↦ rfl
  have hlt0 := computable_rat_lt_bool hsum hsnd
  have hlt : Computable fun p : ((σ × ℕ) × RatBound α) × ℚ ↦
      decide (q p.1.1.1 p.1.2.1 p.1.1.2 + (2 : ℚ)⁻¹ ^ p.1.1.2 < p.2) :=
    hlt0.of_eq fun _ ↦ rfl
  have hres0 := computable_option_all hopt hlt
  exact hres0.of_eq fun _ ↦ rfl

/-- Uniform computability of `ratBoundCertAt` in a parameter `s : σ`, precision `p : ℕ`, and bound
`b : RatBound α`. -/
theorem computable_ratBoundCertAt_param {σ α : Type*} [Primcodable σ] [Primcodable α]
    {q : σ → α → ℕ → ℚ} (hq : Computable fun z : σ × α × ℕ ↦ q z.1 z.2.1 z.2.2) :
    Computable fun z : (σ × ℕ) × RatBound α ↦ ratBoundCertAt (q z.1.1) z.1.2 z.2 :=
  (Primrec.and.to_comp.comp (computable_ratBoundLoCert hq) (computable_ratBoundHiCert hq)).of_eq
    fun z ↦ (ratBoundCertAt_def (q z.1.1) z.1.2 z.2).symm

/-- Uniform computability of `ratBoxCertAt` in `(s, p, B) : σ × ℕ × RatBox α` whenever `q` is
computable on `σ × α × ℕ`. -/
theorem computable_ratBoxCertAt_param {σ α : Type*} [Primcodable σ] [Primcodable α]
    {q : σ → α → ℕ → ℚ} (hq : Computable fun z : σ × α × ℕ ↦ q z.1 z.2.1 z.2.2) :
    Computable fun z : σ × ℕ × RatBox α ↦ ratBoxCertAt (q z.1) z.2.1 z.2.2 := by
  have hall : Computable fun w : (σ × ℕ) × RatBox α ↦
      w.2.all (fun b ↦ ratBoundCertAt (q w.1.1) w.1.2 b) :=
    computable_list_all Computable.snd
      ((computable_ratBoundCertAt_param hq).comp
        ((Computable.fst.comp Computable.fst).pair Computable.snd))
  exact (hall.comp
    ((Computable.fst.pair (Computable.fst.comp Computable.snd)).pair
      (Computable.snd.comp Computable.snd))).of_eq fun z ↦
    (ratBoxCertAt_def (q z.1) z.2.1 z.2.2).symm

/-- If `q : α → ℕ → ℚ` is binary computable (`Computable₂ q`), then `ratBoxCertAt q` is binary
computable in `(p, B) : ℕ × RatBox α`. -/
theorem computable₂_ratBoxCertAt {α : Type*} [Primcodable α] {q : α → ℕ → ℚ}
    (hq : Computable₂ q) : Computable₂ (ratBoxCertAt q) := by
  have hq' : Computable fun z : Unit × α × ℕ ↦ q z.2.1 z.2.2 :=
    hq.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)
  exact Computable₂.mk
    (((computable_ratBoxCertAt_param (q := fun _ ↦ q) hq').comp
      ((Computable.const ()).pair Computable.id)).of_eq fun _ ↦ rfl)

/-- Parametric `REPred` open-box evaluation for any family `x : σ → α → ℝ` admitting a uniform
computable `2 ^ (-p)`-approximation `q : σ → α → ℕ → ℚ`. -/
theorem rePred_evalRatBox_of_cauchy_param {σ α : Type*} [Primcodable σ] [Primcodable α]
    {x : σ → α → ℝ} {q : σ → α → ℕ → ℚ}
    (hq_comp : Computable fun z : σ × α × ℕ ↦ q z.1 z.2.1 z.2.2)
    (hq_err : ∀ (s : σ) (a : α) (p : ℕ), |x s a - (q s a p : ℝ)| ≤ (2 : ℝ) ^ (-(p : ℤ))) :
    REPred fun sb : σ × RatBox α ↦ evalRatBox (x sb.1) sb.2 := by
  have hc := (computable_ratBoxCertAt_param hq_comp).comp
    ((Computable.fst.comp Computable.fst).pair
      (Computable.snd.pair (Computable.snd.comp Computable.fst)))
  have hcert : ComputablePred fun z : (σ × RatBox α) × ℕ ↦
      ratBoxCertAt (q z.1.1) z.2 z.1.2 = true :=
    computablePred_eq hc (Computable.const true)
  exact (ComputablePred.rePred_exists (p := fun sb p ↦
    ratBoxCertAt (q sb.1) p sb.2 = true) hcert).of_eq fun sb ↦
      (evalRatBox_iff_exists_ratBoxCertAt (hq_err sb.1) sb.2).symm

/-- For any single sequence `x : α → ℝ` with binary computable `2 ^ (-p)`-approximations `q`,
the set `{B : RatBox α | evalRatBox x B}` is recursively enumerable (`REPred`). -/
theorem rePred_evalRatBox_of_cauchy {α : Type*} [Primcodable α]
    {x : α → ℝ} {q : α → ℕ → ℚ} (hq_comp : Computable₂ q)
    (hq_err : ∀ (a : α) (p : ℕ), |x a - (q a p : ℝ)| ≤ (2 : ℝ) ^ (-(p : ℤ))) :
    REPred fun B : RatBox α ↦ evalRatBox x B := by
  have hq' : Computable fun z : Unit × α × ℕ ↦ q z.2.1 z.2.2 :=
    hq_comp.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)
  have h1 : REPred fun sb : Unit × RatBox α ↦ evalRatBox x sb.2 :=
    rePred_evalRatBox_of_cauchy_param (x := fun _ : Unit ↦ x) (q := fun _ ↦ q) hq'
      fun _ a p ↦ hq_err a p
  have h2 : Computable fun B : RatBox α ↦ ((), B) := (Computable.const ()).pair Computable.id
  exact Partrec.comp (f := fun sb : Unit × RatBox α ↦
    Part.assert (evalRatBox x sb.2) fun _ ↦ Part.some ()) h1 h2

/-- Bridge to `cauchyRepReal`: if `seq : ℕ → ℝ` is `(Representation.natRep, cauchyRepReal)`-
computable, then `{B : RatBox ℕ | evalRatBox seq B}` is recursively enumerable (`REPred`). -/
theorem rePred_evalRatBox_of_isComputableMap_cauchyRepReal {seq : ℕ → ℝ}
    (hseq : IsComputableMap Weihrauch.Representation.natRep cauchyRepReal (seq : ℕ →. ℝ)) :
    REPred fun B : RatBox ℕ ↦ evalRatBox seq B := by
  obtain ⟨μ, hμ, herr⟩ := isComputableMap_nat_cauchyRepReal_iff.mp hseq
  exact rePred_evalRatBox_of_cauchy hμ herr

end RationalBoxes

end Papers.arxiv_2112_14416
