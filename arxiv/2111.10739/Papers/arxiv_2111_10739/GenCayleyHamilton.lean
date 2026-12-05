module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mario DeFranco, "Verification of the Jacobian Conjecture for d-linear maps in two variables",
arXiv:2111.10739 (v1), https://arxiv.org/abs/2111.10739. Original paper copyright (c) 2021 Mario
DeFranco, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2111_10739.Defs
public import Papers.arxiv_2111_10739.LastRep

import Mathlib.Data.Finset.Powerset
import Mathlib.GroupTheory.Perm.Fin

/-!
# Generalized Cayley--Hamilton Identities for $d$-Linear Maps

Formalizes Theorem `` (`generalizationCH_one`, `generalizationCH_two`)
from Mario DeFranco, *Verification of the Jacobian Conjecture for $d$-linear maps in two
variables* (`arXiv:2111.10739v1`, Section 2), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_10739.generalizationCH_one`,
  `Papers.arxiv_2111_10739.generalizationCH_two`: both generalized Cayley--Hamilton identities
  in `CoeffRing n`, proved via the sign-reversing involutions $I_1, I_2$.

## Source correspondence

- Theorem `` (`main.tex:166-307`), Eqs. ``
  and ``: `generalizationCH_one`, `generalizationCH_two`.

## Formalization Notes

Equation `` (`main.tex:171`) prints $k$ instead of $n - k$ in
$z(\mathrm{fern}_{d,k}, (u_0, u_n; \nu))$ and $I(\alpha - \alpha_1, k)$; `generalizationCH_one`
formalizes the intended $n - k$ identity (`main.tex:190`). See `Errata.lean` and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2111_10739

/-! ### 1. Sign-Reversing Involutions $I_1, I_2$ and Generalized Cayley--Hamilton Identities -/

section GenCayleyHamilton

private def IsLastHit {m n : ℕ} (lam : Fin (m + 1) → Fin n) (S : Finset (Fin n))
    (h : Fin (m + 1)) : Prop := lam h ∈ S ∧ ∀ i : Fin (m + 1), h < i → lam i ∉ S

private lemma isLastHit_unique {m n : ℕ} {lam : Fin (m + 1) → Fin n} {S : Finset (Fin n)}
    {h h' : Fin (m + 1)} (hh : IsLastHit lam S h) (hh' : IsLastHit lam S h') : h = h' :=
  (lt_trichotomy h h').elim (fun hlt ↦ absurd hh'.1 (hh.2 h' hlt))
    (Or.rec id fun hgt ↦ absurd hh.1 (hh'.2 h hgt))

private lemma exists_isLastHit_of_exists {m n : ℕ} {lam : Fin (m + 1) → Fin n}
    {S : Finset (Fin n)} (hex : ∃ i : Fin (m + 1), lam i ∈ S) :
    ∃ h : Fin (m + 1), IsLastHit lam S h := by
  classical
  let H := Finset.univ.filter fun i : Fin (m + 1) ↦ lam i ∈ S
  have hne : H.Nonempty := let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  exact ⟨H.max' hne, (Finset.mem_filter.mp (H.max'_mem hne)).2, fun i hi him ↦
    absurd (H.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, him⟩)) (not_le.mpr hi)⟩

private lemma exists_isLastRep_or_isLastHit {m n : ℕ} (S : Finset (Fin n))
    (hm : m + S.card = n) (lam : Fin (m + 1) → Fin n) :
    (∃ l₁ l₂ : Fin (m + 1), IsLastRep lam l₁ l₂) ∨ (∃ h : Fin (m + 1), IsLastHit lam S h) := by
  classical by_cases hinj : Function.Injective lam
  · right; by_contra hno
    have hdisj : Disjoint (Finset.univ.image lam) S := Finset.disjoint_left.mpr fun _ hx hxS ↦ by
      rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
      exact hno (exists_isLastHit_of_exists ⟨i, hxS⟩)
    have hcard : (Finset.univ.image lam ∪ S).card ≤ n := by
      simpa using Finset.card_le_univ (Finset.univ.image lam ∪ S)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
      Finset.card_fin] at hcard; omega
  · left; exact exists_isLastRep_of_not_injective hinj

private lemma orderIsoOfFin_apply_eq {n : ℕ} (S : Finset (Fin n)) (i : Fin S.card) :
    (S.orderIsoOfFin rfl i : S) = ⟨S.orderEmbOfFin rfl i, S.orderEmbOfFin_mem rfl i⟩ :=
  Subtype.ext (Finset.coe_orderIsoOfFin_apply S rfl i)
private def labelByElem {d n : ℕ} (S : Finset (Fin n)) (ρ : LevelLabeling d n S.card)
    (s : S) : Fin (d - 1) → Fin n := ρ ((S.orderIsoOfFin rfl).symm s)
private def elemToLabel {d n : ℕ} (S : Finset (Fin n)) (f : S → Fin (d - 1) → Fin n) :
    LevelLabeling d n S.card := fun i ↦ f ⟨S.orderEmbOfFin rfl i, S.orderEmbOfFin_mem rfl i⟩
@[simp] private lemma labelByElem_elemToLabel {d n : ℕ} (S : Finset (Fin n))
    (f : S → Fin (d - 1) → Fin n) (s : S) : labelByElem S (elemToLabel S f) s = f s := by
  refine congrArg f (Subtype.ext ?_); dsimp only [labelByElem, elemToLabel]
  rw [← Finset.coe_orderIsoOfFin_apply S rfl, (S.orderIsoOfFin rfl).apply_symm_apply]
@[simp] private lemma elemToLabel_labelByElem {d n : ℕ} (S : Finset (Fin n))
    (ρ : LevelLabeling d n S.card) : elemToLabel S (labelByElem S ρ) = ρ := by
  ext i j
  simp only [elemToLabel, labelByElem, ← orderIsoOfFin_apply_eq, OrderIso.symm_apply_apply]
private lemma elemToLabel_congr_eq {d n : ℕ} {S₁ S₂ : Finset (Fin n)} (hS : S₁ = S₂)
    (f : S₁ → Fin (d - 1) → Fin n) (ρ : LevelLabeling d n S₂.card)
    (hf : ∀ s : S₁, f s = labelByElem S₂ ρ ⟨s.1, hS ▸ s.2⟩) (i : Fin S₁.card) :
    elemToLabel S₁ f i = ρ (i.cast (congrArg Finset.card hS)) := by
  subst hS; simpa only [elemToLabel, Fin.cast_refl, id_eq] using
    (hf ⟨S₁.orderEmbOfFin rfl i, S₁.orderEmbOfFin_mem rfl i⟩).trans
      (congrFun (elemToLabel_labelByElem S₁ ρ) i)

private lemma levelCount_eq_sum {d n k : ℕ} (ν : LevelLabeling d n k) (r : Fin n) :
    levelCount ν r = ∑ i : Fin k, (Finset.univ.filter fun j : Fin (d - 1) ↦ ν i j = r).card := by
  classical simp only [levelCount_def, Finset.card_filter, Fintype.sum_prod_type]
private lemma levelCount_cast {d n k k' : ℕ} (h : k = k') (ν : LevelLabeling d n k') (r : Fin n) :
    levelCount (fun i : Fin k ↦ ν (i.cast h)) r = levelCount ν r := by
  rw [levelCount_eq_sum, levelCount_eq_sum]
  exact Fintype.sum_equiv (Fin.castOrderIso h).toEquiv _ _ fun _ ↦ rfl
private lemma levelCount_elemToLabel {d n : ℕ} (S : Finset (Fin n))
    (f : S → Fin (d - 1) → Fin n) (r : Fin n) : levelCount (elemToLabel S f) r =
      ∑ s : S, (Finset.univ.filter fun j : Fin (d - 1) ↦ f s j = r).card := by
  classical rw [levelCount_eq_sum]
  exact Fintype.sum_equiv (S.orderIsoOfFin rfl).toEquiv _ _ fun i ↦ by
    simp only [elemToLabel, RelIso.coe_fn_toEquiv, ← orderIsoOfFin_apply_eq]
private lemma permLabelWeight_elemToLabel {d n : ℕ} (S : Finset (Fin n))
    (σ : Equiv.Perm S) (f : S → Fin (d - 1) → Fin n) :
    permLabelWeight d S rfl σ (elemToLabel S f) = (-1 : CoeffRing n) ^ numCycles σ *
      ∏ s : S, (aVar s.1 (σ s).1 * ∏ j : Fin (d - 1), aVar s.1 (f s j)) := by
  rw [permLabelWeight_def]; congr 1
  refine Eq.symm (Fintype.prod_equiv (S.orderIsoOfFin rfl).symm.toEquiv _ _ fun s ↦ ?_)
  have hs := orderIsoOfFin_apply_eq S ((S.orderIsoOfFin rfl).symm s)
  rw [(S.orderIsoOfFin rfl).apply_symm_apply] at hs
  have hs' : S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm s) = s.1 :=
    congrArg Subtype.val hs.symm
  dsimp only [RelIso.coe_fn_toEquiv, elemToLabel]; rw [← hs, hs']

private lemma coe_finRotate_val_mod {len : ℕ} (hlen : 0 < len) (t : Fin len) :
    (finRotate len t).1 = (t.1 + 1) % len := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hlen; rw [coe_finRotate]; split_ifs with hlast
  · rw [show t.1 = m by simpa [Fin.last] using congrArg Fin.val hlast, Nat.mod_self]
  · have := t.2; have hne : t.1 ≠ m := fun heq ↦ hlast (Fin.ext (by simpa [Fin.last] using heq))
    exact (Nat.mod_eq_of_lt (by omega)).symm
private lemma coe_finRotate_symm_val {b : ℕ} (hb : 0 < b) (t : Fin b) :
    ((finRotate b).symm t).1 = if t.1 = 0 then b - 1 else t.1 - 1 := by
  have h1 : finRotate b ⟨if t.1 = 0 then b - 1 else t.1 - 1,
      by split_ifs <;> have := t.2 <;> omega⟩ = t := by
    refine Fin.ext ?_; rw [coe_finRotate_val_mod hb]; split_ifs with ht
    · rw [Nat.sub_add_cancel hb, Nat.mod_self, ht]
    · have := t.2; rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero ht), Nat.mod_eq_of_lt this]
  exact congrArg Fin.val ((Equiv.symm_apply_eq (finRotate b)).mpr h1.symm)
private lemma finRotate_pow_zero_val {len : ℕ} (hlen : 0 < len) (t : ℕ) :
    ((finRotate len ^ t) ⟨0, hlen⟩).1 = t % len := by
  induction t with
  | zero => simp [Nat.zero_mod]
  | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, coe_finRotate_val_mod hlen, ih, Nat.add_mod,
      Nat.mod_mod, ← Nat.add_mod]
private lemma neg_one_pow_numCycles_permCongr_sumCongr_finRotate {n len : ℕ}
    {α : Type*} [Fintype α] [DecidableEq α] {β : Type*} [Fintype β] [DecidableEq β]
    (hlen : 1 ≤ len) (σ : Equiv.Perm α) (e : α ⊕ Fin len ≃ β) :
    (-1 : CoeffRing n) ^ numCycles (e.permCongr (Equiv.Perm.sumCongr σ (finRotate len))) =
      -((-1 : CoeffRing n) ^ numCycles σ) := by
  have hint : ((-1 : ℤ) ^ numCycles (e.permCongr (Equiv.Perm.sumCongr σ (finRotate len)))) =
      -((-1 : ℤ) ^ numCycles σ) := by
    rw [neg_one_pow_numCycles, neg_one_pow_numCycles, ← Fintype.card_congr e, Fintype.card_sum,
      Fintype.card_fin, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Units.val_mul,
      sign_finRotate, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    have hpow : (-1 : ℤ) ^ len * (-1 : ℤ) ^ (len - 1) = -1 := by
      rw [← pow_add, show len + (len - 1) = 2 * (len - 1) + 1 by omega, pow_succ, pow_mul]
      norm_num
    rw [pow_add]; linear_combination ((-1 : ℤ) ^ Fintype.card α * (Equiv.Perm.sign σ : ℤ)) * hpow
  simpa using congrArg (Int.castRingHom (CoeffRing n)) hint

private lemma sum_add_sum_eq_sum_equiv {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [AddCommMonoid M] (e : α ⊕ β ≃ γ) (f : α → M) (g : β → M) (h : γ → M)
    (hf : ∀ a, f a = h (e (Sum.inl a))) (hg : ∀ b, g b = h (e (Sum.inr b))) :
    (∑ a, f a) + ∑ b, g b = ∑ c, h c :=
  (Fintype.sum_sum_type (Sum.elim f g)).symm.trans
    (Fintype.sum_equiv e _ _ (fun | Sum.inl a => hf a | Sum.inr b => hg b))
private lemma prod_mul_prod_eq_prod_equiv {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [CommMonoid M] (e : α ⊕ β ≃ γ) (f : α → M) (g : β → M) (h : γ → M)
    (hf : ∀ a, f a = h (e (Sum.inl a))) (hg : ∀ b, g b = h (e (Sum.inr b))) :
    (∏ a, f a) * ∏ b, g b = ∏ c, h c :=
  (Fintype.prod_sum_type (Sum.elim f g)).symm.trans
    (Fintype.prod_equiv e _ _ (fun | Sum.inl a => hf a | Sum.inr b => hg b))

private def splitFinEquiv (k a b : ℕ) (hk : a + b ≤ k) : Fin (k - b) ⊕ Fin b ≃ Fin k where
  toFun
    | Sum.inl i => if _ : i.1 < a then ⟨i.1, by omega⟩ else ⟨i.1 + b, by have := i.2; omega⟩
    | Sum.inr t => ⟨a + t.1, by have := t.2; omega⟩
  invFun h := if _ : h.1 < a then Sum.inl ⟨h.1, by have := h.2; omega⟩
    else if _ : h.1 < a + b then Sum.inr ⟨h.1 - a, by omega⟩
    else Sum.inl ⟨h.1 - b, by have := h.2; omega⟩
  left_inv
    | Sum.inl i => by
      have := i.2; dsimp; by_cases hi : i.1 < a
      · rw [dite_eq_left hi, dite_eq_left hi]
      · rw [dite_eq_right hi, dite_eq_right (by dsimp; omega), dite_eq_right (by dsimp; omega)]
        exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    | Sum.inr t => by
      have := t.2; dsimp; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
  right_inv h := by
    have := h.2; dsimp; by_cases h1 : h.1 < a
    · rw [dite_eq_left h1]; exact dite_eq_left h1
    · by_cases h2 : h.1 < a + b
      · rw [dite_eq_right h1, dite_eq_left h2]; exact Fin.ext (by dsimp; omega)
      · rw [dite_eq_right h1, dite_eq_right h2]; dsimp; rw [dite_eq_right (by omega)]
        exact Fin.ext (by dsimp; omega)
private lemma splitFinEquiv_inl {k a b : ℕ} (hk : a + b ≤ k) (i : Fin (k - b)) :
    (splitFinEquiv k a b hk (Sum.inl i)).1 = if i.1 < a then i.1 else i.1 + b := by
  dsimp only [splitFinEquiv, Equiv.coe_fn_mk]; split_ifs <;> rfl
private lemma splitFinEquiv_inr {k a b : ℕ} (hk : a + b ≤ k) (t : Fin b) :
    (splitFinEquiv k a b hk (Sum.inr t)).1 = a + t.1 := rfl
private abbrev segCond (s : Bool) (a b : ℕ) : Prop := Bool.rec (a < b) (a ≤ b) s
private instance instDecidableSegCond (s : Bool) (a b : ℕ) : Decidable (segCond s a b) :=
  Bool.rec (Nat.decLt a b) (Nat.decLe a b) s
private def segFinEquiv (k a b : ℕ) (s : Bool) (hk : Bool.rec (a + b ≤ k) (a + 1 + b ≤ k) s) :
    Fin (k - b) ⊕ Fin b ≃ Fin k :=
  match s with
  | false => splitFinEquiv k a b hk
  | true => (Equiv.sumCongr (Equiv.refl _) (finRotate b).symm).trans
      (splitFinEquiv k (a + 1) b hk)
private lemma segFinEquiv_inl (k a b : ℕ) (s : Bool)
    (hk : Bool.rec (a + b ≤ k) (a + 1 + b ≤ k) s) (i : Fin (k - b)) :
    (segFinEquiv k a b s hk (Sum.inl i)).1 = if segCond s i.1 a then i.1 else i.1 + b := by
  cases s
  · simp [segFinEquiv, splitFinEquiv_inl]
  · simp only [segFinEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply,
      splitFinEquiv_inl]
    by_cases hi : i.1 ≤ a <;> [rw [ite_eq_left (by omega), ite_eq_left hi];
      rw [ite_eq_right (by omega), ite_eq_right hi]]
private lemma segFinEquiv_inr (k a b : ℕ) (s : Bool)
    (hk : Bool.rec (a + b ≤ k) (a + 1 + b ≤ k) s) (t : Fin b) :
    (segFinEquiv k a b s hk (Sum.inr t)).1 = if s = true ∧ t.1 = 0 then a + b else a + t.1 := by
  have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) t.2
  cases s
  · simp [segFinEquiv, splitFinEquiv_inr]
  · simp only [segFinEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
      splitFinEquiv_inr, coe_finRotate_symm_val hb t, true_and]; split_ifs <;> omega

private noncomputable def sumFinEquivOfDisjoint {n len : ℕ} (S : Finset (Fin n))
    (cMap : Fin len → Fin n) (hc_inj : Function.Injective cMap)
    (hdisj : Disjoint S (Finset.univ.image cMap)) :
    S ⊕ Fin len ≃ ↑(S ∪ Finset.univ.image cMap) where
  toFun
    | Sum.inl s => ⟨s.1, Finset.mem_union_left _ s.2⟩
    | Sum.inr t =>
      ⟨cMap t, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  invFun s' := if hs : s'.1 ∈ S then Sum.inl ⟨s'.1, hs⟩
    else Sum.inr (Classical.choose
      (Finset.mem_image.mp ((Finset.mem_union.mp s'.2).resolve_left hs)))
  left_inv
    | Sum.inl s => by simp [s.2]
    | Sum.inr t => by
      have hnot : cMap t ∉ S := fun hm ↦
        Finset.disjoint_left.mp hdisj hm (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      simp only [hnot, ↓reduceDIte, Sum.inr.injEq]
      exact hc_inj (Classical.choose_spec (Finset.mem_image.mp ((Finset.mem_union.mp
        (Finset.mem_union_right S (Finset.mem_image_of_mem cMap (Finset.mem_univ t)))).resolve_left
        hnot))).2
  right_inv s' := by
    by_cases hs : s'.1 ∈ S
    · simp [hs]
    · simp only [hs, ↓reduceDIte]; exact Subtype.ext (Classical.choose_spec
        (Finset.mem_image.mp ((Finset.mem_union.mp s'.2).resolve_left hs))).2

private noncomputable def fernTerm (d : ℕ) {n m : ℕ} (lam : Fin (m + 1) → Fin n)
    (ν : LevelLabeling d n m) : CoeffRing n :=
  ∏ h : Fin m, (aVar (lam h.castSucc) (lam h.succ) *
    ∏ j : Fin (d - 1), aVar (lam h.castSucc) (ν h j))

private structure KElem (d n : ℕ) (u₀ uₙ : Fin n) (α : Fin n → ℕ) where
  m : ℕ
  S : Finset (Fin n)
  hm : m + S.card = n
  lam : Fin (m + 1) → Fin n
  hlam0 : lam 0 = u₀
  hlamLast : lam (Fin.last m) = uₙ
  nu : LevelLabeling d n m
  sigma : Equiv.Perm S
  rho : LevelLabeling d n S.card
  hcount : ∀ r : Fin n, levelCount nu r + levelCount rho r = α r

section KElemTheory
variable {d n : ℕ} {u₀ uₙ : Fin n} {α : Fin n → ℕ}
private lemma KElem.ext {x y : KElem d n u₀ uₙ α} (hm : x.m = y.m) (hS : x.S = y.S)
    (hlam : ∀ i : Fin (x.m + 1), x.lam i = y.lam (i.cast (congrArg (· + 1) hm)))
    (hnu : ∀ i : Fin x.m, x.nu i = y.nu (i.cast hm))
    (hsigma : ∀ s : x.S, (x.sigma s).1 = (y.sigma ⟨s.1, hS ▸ s.2⟩).1)
    (hrho : ∀ i : Fin x.S.card, x.rho i = y.rho (i.cast (congrArg Finset.card hS))) : x = y := by
  rcases x with ⟨_, _, _, _, _, _, _, _, _, _⟩; rcases y with ⟨_, _, _, _, _, _, _, _, _, _⟩
  simp only at hm hS; subst hm hS
  congr 1; exacts [funext hlam, funext hnu, Equiv.Perm.ext fun s ↦ Subtype.ext (hsigma s),
    funext hrho]

private noncomputable instance instFintypeKElem : Fintype (KElem d n u₀ uₙ α) := by
  classical
  let P := Σ (m : Fin (n + 1)) (S : Finset (Fin n)),
    (Fin (m.1 + 1) → Fin n) × LevelLabeling d n m.1 × Equiv.Perm S × LevelLabeling d n S.card
  let Q := { p : P // p.1.1 + p.2.1.card = n ∧ p.2.2.1 0 = u₀ ∧
    p.2.2.1 (Fin.last p.1.1) = uₙ ∧ ∀ r, levelCount p.2.2.2.1 r + levelCount p.2.2.2.2.2 r = α r }
  exact Fintype.ofEquiv Q
    { toFun := fun q ↦ ⟨q.1.1.1, q.1.2.1, q.2.1, q.1.2.2.1, q.2.2.1, q.2.2.2.1,
        q.1.2.2.2.1, q.1.2.2.2.2.1, q.1.2.2.2.2.2, q.2.2.2.2⟩
      invFun := fun x ↦ ⟨⟨⟨x.m, by have := x.hm; omega⟩, x.S, x.lam, x.nu, x.sigma, x.rho⟩,
        x.hm, x.hlam0, x.hlamLast, x.hcount⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _, _, _, _, _⟩, _⟩ ↦ rfl
      right_inv := fun x ↦ by cases x; rfl }

private noncomputable def KElem.weight (x : KElem d n u₀ uₙ α) : CoeffRing n :=
  fernTerm d x.lam x.nu * permLabelWeight d x.S rfl x.sigma x.rho
private def KElem.InDomain (x : KElem d n u₀ uₙ α) : Prop :=
  ∃ l₁ l₂ : Fin (x.m + 1), IsLastRep x.lam l₁ l₂ ∧
    ∀ h : Fin (x.m + 1), IsLastHit x.lam x.S h → h < l₁
private def KElem.InImage (x : KElem d n u₀ uₙ α) : Prop :=
  ∃ h : Fin (x.m + 1), IsLastHit x.lam x.S h ∧
    ∀ l₁ l₂ : Fin (x.m + 1), IsLastRep x.lam l₁ l₂ → l₁ < h
private lemma KElem.inDomain_iff_not_inImage (x : KElem d n u₀ uₙ α) :
    x.InDomain ↔ ¬x.InImage := by
  refine ⟨fun ⟨l₁, l₂, hl, hdom⟩ ⟨h, hh, himg⟩ ↦
      absurd ((hdom h hh).trans (himg l₁ l₂ hl)) (lt_irrefl h), fun hnimg ↦ ?_⟩
  by_cases hrep : ∃ l₁ l₂ : Fin (x.m + 1), IsLastRep x.lam l₁ l₂
  · rcases hrep with ⟨l₁, l₂, hl⟩; refine ⟨l₁, l₂, hl, fun h hh ↦ ?_⟩
    rcases lt_trichotomy h l₁ with hlt | rfl | hgt
    exacts [hlt, absurd (hl.2.1 ▸ hh.1) (hh.2 l₂ hl.1), False.elim (hnimg ⟨h, hh,
      fun _ _ hl' ↦ (hl.unique hl').1 ▸ hgt⟩)]
  · rcases exists_isLastRep_or_isLastHit x.S x.hm x.lam with hl | ⟨h, hh⟩
    exacts [(hrep hl).elim, False.elim (hnimg ⟨h, hh, fun l₁ l₂ hl ↦ (hrep ⟨l₁, l₂, hl⟩).elim⟩)]
private lemma KElem.not_inDomain_of_inImage {x : KElem d n u₀ uₙ α} (hy : x.InImage) :
    ¬x.InDomain := fun hx ↦ (x.inDomain_iff_not_inImage.mp hx) hy

/-! #### Core forward map `tauGen` (`Domain → Image`) -/

private noncomputable def domL₁ {x : KElem d n u₀ uₙ α} (hx : x.InDomain) : Fin (x.m + 1) :=
  Classical.choose hx
private noncomputable def domL₂ {x : KElem d n u₀ uₙ α} (hx : x.InDomain) : Fin (x.m + 1) :=
  Classical.choose (Classical.choose_spec hx)
private lemma domL_spec {x : KElem d n u₀ uₙ α} (hx : x.InDomain) :
    IsLastRep x.lam (domL₁ hx) (domL₂ hx) ∧
      ∀ h : Fin (x.m + 1), IsLastHit x.lam x.S h → h < domL₁ hx :=
  Classical.choose_spec (Classical.choose_spec hx)
private noncomputable def tauLen {x : KElem d n u₀ uₙ α} (hx : x.InDomain) : ℕ :=
  (domL₂ hx).1 - (domL₁ hx).1
private noncomputable abbrev tauM {x : KElem d n u₀ uₙ α} (hx : x.InDomain) : ℕ := x.m - tauLen hx
private lemma domL_bounds {x : KElem d n u₀ uₙ α} (hx : x.InDomain) :
    (domL₁ hx).1 < (domL₂ hx).1 ∧ (domL₂ hx).1 ≤ x.m ∧
      tauLen hx = (domL₂ hx).1 - (domL₁ hx).1 ∧ 0 < tauLen hx :=
  ⟨(domL_spec hx).1.1, Nat.lt_succ_iff.mp (domL₂ hx).2, rfl, Nat.sub_pos_of_lt (domL_spec hx).1.1⟩
private lemma tauM_add_tauLen {x : KElem d n u₀ uₙ α} (hx : x.InDomain) :
    tauM hx + tauLen hx = x.m := by rcases domL_bounds hx with ⟨_, _, _, _⟩; dsimp [tauM]; omega

private noncomputable def tauCMap {x : KElem d n u₀ uₙ α} (hx : x.InDomain)
    (t : Fin (tauLen hx)) : Fin n :=
  x.lam ⟨(domL₁ hx).1 + t.1, by rcases domL_bounds hx with ⟨_, _, _, _⟩; have := t.2; omega⟩
private lemma tauCMap_inj {x : KElem d n u₀ uₙ α} (hx : x.InDomain) :
    Function.Injective (tauCMap hx) := fun a b hab ↦ by
  rcases domL_bounds hx with ⟨_, _, _, _⟩
  have hlt : ∀ {u v : Fin (tauLen hx)}, u < v → tauCMap hx u ≠ tauCMap hx v := fun {u v} huv ↦
    (domL_spec hx).1.ne_of_le_lt_lt (Fin.le_def.mpr (Nat.le_add_right _ _))
      (Fin.lt_def.mpr (Nat.add_lt_add_left huv _)) (Fin.lt_def.mpr (by have := v.2; dsimp; omega))
  exact (lt_trichotomy a b).elim (fun h ↦ absurd hab (hlt h))
    (Or.rec id fun h ↦ absurd hab.symm (hlt h))
private lemma tauDisjoint {x : KElem d n u₀ uₙ α} (hx : x.InDomain) :
    Disjoint x.S (Finset.univ.image (tauCMap hx)) := by
  rw [Finset.disjoint_left]; rintro _ hS hC; rcases Finset.mem_image.mp hC with ⟨t, -, rfl⟩
  rcases domL_spec hx with ⟨hl, hdom⟩; rcases domL_bounds hx with ⟨_, _, _, _⟩; have := t.2
  by_cases ht : t.1 = 0
  · have hm : x.lam (domL₂ hx) ∈ x.S := by
      rw [tauCMap, show (⟨(domL₁ hx).1 + t.1, by omega⟩ : Fin (x.m + 1)) = domL₁ hx from
        Fin.ext (by dsimp; omega), hl.2.1] at hS; exact hS
    rcases exists_isLastHit_of_exists ⟨domL₂ hx, hm⟩ with ⟨h, hh⟩
    exact absurd hm (hh.2 _ ((hdom h hh).trans hl.1))
  · rcases exists_isLastHit_of_exists ⟨⟨(domL₁ hx).1 + t.1, by omega⟩, hS⟩ with ⟨h, hh⟩
    exact absurd hS (hh.2 _ ((hdom h hh).trans (Fin.lt_def.mpr (by dsimp; omega))))

private noncomputable abbrev tauS {x : KElem d n u₀ uₙ α} (hx : x.InDomain) : Finset (Fin n) :=
  x.S ∪ Finset.univ.image (tauCMap hx)
private lemma tauHm {x : KElem d n u₀ uₙ α} (hx : x.InDomain) : tauM hx + (tauS hx).card = n := by
  rw [Finset.card_union_of_disjoint (tauDisjoint hx),
    Finset.card_image_of_injective _ (tauCMap_inj hx), Finset.card_fin]
  have := tauM_add_tauLen hx; have := x.hm; omega
private noncomputable def tauEquiv {x : KElem d n u₀ uₙ α} (hx : x.InDomain) :
    x.S ⊕ Fin (tauLen hx) ≃ tauS hx :=
  sumFinEquivOfDisjoint x.S (tauCMap hx) (tauCMap_inj hx) (tauDisjoint hx)
private lemma tauEquiv_inl {x : KElem d n u₀ uₙ α} (hx : x.InDomain) (s : x.S) :
    (tauEquiv hx (Sum.inl s)).1 = s.1 := rfl
private lemma tauEquiv_inr {x : KElem d n u₀ uₙ α} (hx : x.InDomain) (t : Fin (tauLen hx)) :
    (tauEquiv hx (Sum.inr t)).1 = tauCMap hx t := rfl

private noncomputable def tauLam {x : KElem d n u₀ uₙ α} (hx : x.InDomain)
    (i : Fin (tauM hx + 1)) : Fin n :=
  if _ : i.1 < (domL₁ hx).1 then
    x.lam ⟨i.1, by have := tauM_add_tauLen hx; rcases domL_bounds hx with ⟨_, _, _, _⟩; omega⟩
  else x.lam ⟨i.1 + tauLen hx, by have := tauM_add_tauLen hx; have := i.2; omega⟩
private lemma tauLam_lt {x : KElem d n u₀ uₙ α} (hx : x.InDomain) (i : Fin (tauM hx + 1))
    (hi : i.1 < (domL₁ hx).1) : tauLam hx i = x.lam ⟨i.1, by
      have := tauM_add_tauLen hx; rcases domL_bounds hx with ⟨_, _, _, _⟩; omega⟩ :=
  dite_eq_left hi
private lemma tauLam_ge {x : KElem d n u₀ uₙ α} (hx : x.InDomain) (i : Fin (tauM hx + 1))
    (hi : (domL₁ hx).1 ≤ i.1) : tauLam hx i = x.lam ⟨i.1 + tauLen hx, by
      have := tauM_add_tauLen hx; have := i.2; omega⟩ := dite_eq_right (not_lt.mpr hi)
private lemma tauLam_zero {x : KElem d n u₀ uₙ α} (hx : x.InDomain) : tauLam hx 0 = u₀ := by
  rcases domL_bounds hx with ⟨_, _, _, _⟩; have := tauM_add_tauLen hx
  by_cases h0 : (0 : Fin (tauM hx + 1)).1 < (domL₁ hx).1
  · exact (tauLam_lt hx 0 h0).trans x.hlam0
  · have h1 : (domL₁ hx).1 = 0 := by simp only [Fin.val_zero] at h0; omega
    rw [tauLam_ge hx 0 (by simp [h1]), show (⟨(0 : Fin (tauM hx + 1)).1 + tauLen hx,
      by simp; omega⟩ : Fin (x.m + 1)) = domL₂ hx from Fin.ext (by simp; omega),
      ← (domL_spec hx).1.2.1, show domL₁ hx = 0 from Fin.ext h1, x.hlam0]
private lemma tauLam_last {x : KElem d n u₀ uₙ α} (hx : x.InDomain) :
    tauLam hx (Fin.last (tauM hx)) = uₙ := by
  rcases domL_bounds hx with ⟨_, _, _, _⟩; have := tauM_add_tauLen hx
  rw [tauLam_ge hx _ (by simp; omega), show (⟨(Fin.last (tauM hx)).1 + tauLen hx,
    by simp; omega⟩ : Fin (x.m + 1)) = Fin.last x.m from Fin.ext (by simp; omega), x.hlamLast]

private noncomputable def tauSigma {x : KElem d n u₀ uₙ α} (hx : x.InDomain) :
    Equiv.Perm (tauS hx) :=
  (tauEquiv hx).permCongr (Equiv.Perm.sumCongr x.sigma (finRotate (tauLen hx)))
private lemma tauSigma_inl {x : KElem d n u₀ uₙ α} (hx : x.InDomain) (s : x.S) :
    tauSigma hx (tauEquiv hx (Sum.inl s)) = tauEquiv hx (Sum.inl (x.sigma s)) := by simp [tauSigma]
private lemma tauSigma_inr {x : KElem d n u₀ uₙ α} (hx : x.InDomain) (t : Fin (tauLen hx)) :
    tauSigma hx (tauEquiv hx (Sum.inr t)) = tauEquiv hx (Sum.inr (finRotate (tauLen hx) t)) := by
  simp [tauSigma]

private lemma tau_isLastHit {x : KElem d n u₀ uₙ α} (hx : x.InDomain) :
    IsLastHit (tauLam hx) (tauS hx) ⟨(domL₁ hx).1, by
      rcases domL_bounds hx with ⟨_, _, _, _⟩; have := tauM_add_tauLen hx; omega⟩ := by
  rcases domL_bounds hx with ⟨_, _, _, hpos⟩; have := tauM_add_tauLen hx
  refine ⟨?_, fun j hj hmem ↦ ?_⟩
  · rw [tauLam_ge hx _ le_rfl, show (⟨(domL₁ hx).1 + tauLen hx, by omega⟩ : Fin (x.m + 1)) =
      domL₂ hx from Fin.ext (by dsimp; omega), ← (domL_spec hx).1.2.1,
      ← show tauCMap hx ⟨0, hpos⟩ = x.lam (domL₁ hx) from congrArg x.lam (Fin.ext rfl)]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · have hlt : (domL₁ hx).1 < j.1 := Fin.lt_def.mp hj; have hj2 := j.2
    rw [tauLam_ge hx j hlt.le] at hmem
    have hj₀ : domL₂ hx < ⟨j.1 + tauLen hx, by omega⟩ := Fin.lt_def.mpr (by dsimp; omega)
    rcases Finset.mem_union.mp hmem with hjS | hjC
    · rcases exists_isLastHit_of_exists ⟨⟨j.1 + tauLen hx, by omega⟩, hjS⟩ with ⟨h, hh⟩
      exact absurd hjS (hh.2 _ (((domL_spec hx).2 h hh).trans ((domL_spec hx).1.1.trans hj₀)))
    · rcases Finset.mem_image.mp hjC with ⟨t, -, ht⟩; have := t.2
      exact absurd ht ((domL_spec hx).1.ne_of_le_le_lt (Fin.le_def.mpr (by dsimp; omega))
        (Fin.le_def.mpr (by dsimp; omega)) hj₀)

private noncomputable def tauRhoOf {x : KElem d n u₀ uₙ α} (hx : x.InDomain)
    (f_inr : Fin (tauLen hx) → Fin (d - 1) → Fin n) : LevelLabeling d n (tauS hx).card :=
  elemToLabel (tauS hx) (Sum.elim (labelByElem x.S x.rho) f_inr ∘ (tauEquiv hx).symm)
private lemma levelCount_tauRhoOf {x : KElem d n u₀ uₙ α} (hx : x.InDomain)
    (f_inr : Fin (tauLen hx) → Fin (d - 1) → Fin n) (r : Fin n) :
    levelCount (tauRhoOf hx f_inr) r = levelCount x.rho r +
      ∑ t : Fin (tauLen hx), (Finset.univ.filter fun j : Fin (d - 1) ↦ f_inr t j = r).card := by
  rw [tauRhoOf, levelCount_elemToLabel]
  conv_rhs => rw [← elemToLabel_labelByElem x.S x.rho, levelCount_elemToLabel]
  exact (sum_add_sum_eq_sum_equiv (tauEquiv hx) _ _ _ (fun s ↦ by simp) (fun t ↦ by simp)).symm
private noncomputable def tauFinEquiv {x : KElem d n u₀ uₙ α} (hx : x.InDomain)
    (s : Bool) (hs : s = true → (domL₂ hx).1 < x.m) : Fin (tauM hx) ⊕ Fin (tauLen hx) ≃ Fin x.m :=
  segFinEquiv x.m (domL₁ hx).1 (tauLen hx) s (by
    rcases domL_bounds hx with ⟨_, _, _, _⟩
    cases s; exacts [by dsimp; omega, by dsimp; have := hs rfl; omega])
private lemma tauFinEquiv_inl {x : KElem d n u₀ uₙ α} (hx : x.InDomain) (s : Bool)
    (hs : s = true → (domL₂ hx).1 < x.m) (i : Fin (tauM hx)) : (tauFinEquiv hx s hs (Sum.inl i)).1 =
      if segCond s i.1 (domL₁ hx).1 then i.1 else i.1 + tauLen hx := segFinEquiv_inl _ _ _ _ _ _
private lemma tauFinEquiv_inr {x : KElem d n u₀ uₙ α} (hx : x.InDomain) (s : Bool)
    (hs : s = true → (domL₂ hx).1 < x.m) (t : Fin (tauLen hx)) :
    (tauFinEquiv hx s hs (Sum.inr t)).1 =
      if s = true ∧ t.1 = 0 then (domL₁ hx).1 + tauLen hx else (domL₁ hx).1 + t.1 :=
  segFinEquiv_inr _ _ _ _ _ _
private noncomputable def tauNu {x : KElem d n u₀ uₙ α} (hx : x.InDomain)
    (s : Bool) (hs : s = true → (domL₂ hx).1 < x.m) : LevelLabeling d n (tauM hx) :=
  fun i ↦ x.nu (tauFinEquiv hx s hs (Sum.inl i))
private noncomputable def tauFInr {x : KElem d n u₀ uₙ α} (hx : x.InDomain)
    (s : Bool) (hs : s = true → (domL₂ hx).1 < x.m) : Fin (tauLen hx) → Fin (d - 1) → Fin n :=
  fun t ↦ x.nu (tauFinEquiv hx s hs (Sum.inr t))
private lemma tauHcount {x : KElem d n u₀ uₙ α} (hx : x.InDomain)
    (s : Bool) (hs : s = true → (domL₂ hx).1 < x.m) (r : Fin n) :
    levelCount (tauNu hx s hs) r + levelCount (tauRhoOf hx (tauFInr hx s hs)) r = α r := by
  have hnu : levelCount (tauNu hx s hs) r + ∑ t : Fin (tauLen hx),
      (Finset.univ.filter fun j : Fin (d - 1) ↦ tauFInr hx s hs t j = r).card =
      levelCount x.nu r := by
    rw [levelCount_eq_sum (tauNu hx s hs), levelCount_eq_sum x.nu]
    exact sum_add_sum_eq_sum_equiv (tauFinEquiv hx s hs) _ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [levelCount_tauRhoOf, ← add_assoc, add_comm (levelCount (tauNu hx s hs) r), add_assoc, hnu,
    add_comm]; exact x.hcount r
private noncomputable def tauGen {x : KElem d n u₀ uₙ α} (hx : x.InDomain)
    (s : Bool) (hs : s = true → (domL₂ hx).1 < x.m) : KElem d n u₀ uₙ α :=
  ⟨tauM hx, tauS hx, tauHm hx, tauLam hx, tauLam_zero hx, tauLam_last hx, tauNu hx s hs,
    tauSigma hx, tauRhoOf hx (tauFInr hx s hs), tauHcount hx s hs⟩
private noncomputable def tau₁ {x : KElem d n u₀ uₙ α} (hx : x.InDomain) : KElem d n u₀ uₙ α :=
  tauGen hx false (fun h ↦ absurd h Bool.false_ne_true)
private noncomputable def tau₂ {x : KElem d n u₀ uₙ α} (hx : x.InDomain) : KElem d n u₀ uₙ α :=
  tauGen hx (decide ((domL₂ hx).1 < x.m)) (fun h ↦ of_decide_eq_true h)

private lemma tauGen_inImage {x : KElem d n u₀ uₙ α} (hx : x.InDomain)
    (s : Bool) (hs : s = true → (domL₂ hx).1 < x.m) : (tauGen hx s hs).InImage := by
  rcases domL_bounds hx with ⟨_, _, _, _⟩; have := tauM_add_tauLen hx
  have hm : (tauGen hx s hs).m = tauM hx := rfl
  refine ⟨⟨(domL₁ hx).1, by omega⟩, tau_isLastHit hx, fun l₁' l₂' hl' ↦ ?_⟩; by_contra hnot
  have hle : (domL₁ hx).1 ≤ l₁'.1 := not_lt.mp hnot; have h12 : l₁'.1 < l₂'.1 := hl'.1
  have hl2 : l₂'.1 < tauM hx + 1 := hm ▸ l₂'.2
  have heq : x.lam ⟨l₁'.1 + tauLen hx, by omega⟩ = x.lam ⟨l₂'.1 + tauLen hx, by omega⟩ := by
    rw [← tauLam_ge hx ⟨l₁'.1, hl2.trans' (by omega)⟩ hle,
      ← tauLam_ge hx ⟨l₂'.1, hl2⟩ (hle.trans h12.le)]; exact hl'.2.1
  exact absurd heq ((domL_spec hx).1.2.2 _ _
    (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega)))
private lemma tau₁_inImage {x : KElem d n u₀ uₙ α} (hx : x.InDomain) : (tau₁ hx).InImage :=
  tauGen_inImage hx _ _
private lemma tau₂_inImage {x : KElem d n u₀ uₙ α} (hx : x.InDomain) : (tau₂ hx).InImage :=
  tauGen_inImage hx _ _

private lemma tauCMap_finRotate {x : KElem d n u₀ uₙ α} (hx : x.InDomain) (t : Fin (tauLen hx)) :
    tauCMap hx (finRotate (tauLen hx) t) = x.lam ⟨(domL₁ hx).1 + t.1 + 1, by
      rcases domL_bounds hx with ⟨_, _, _, _⟩; have := t.2; omega⟩ := by
  rcases domL_bounds hx with ⟨_, _, _, hpos⟩; have ht2 := t.2
  have hmod := coe_finRotate_val_mod hpos t
  by_cases hlast : t.1 + 1 = tauLen hx
  · have h0 : (finRotate (tauLen hx) t).1 = 0 := by rw [hmod, hlast, Nat.mod_self]
    rw [tauCMap, show (⟨(domL₁ hx).1 + (finRotate (tauLen hx) t).1, by omega⟩ :
        Fin (x.m + 1)) = domL₁ hx from Fin.ext (by dsimp; omega), (domL_spec hx).1.2.1]
    exact congrArg x.lam (Fin.ext (by dsimp; omega))
  · have hlt : (finRotate (tauLen hx) t).1 = t.1 + 1 := by rw [hmod, Nat.mod_eq_of_lt (by omega)]
    exact congrArg x.lam (Fin.ext (by dsimp; omega))

private lemma tauGen_fern_lam_prod {x : KElem d n u₀ uₙ α} (hx : x.InDomain) :
    (∏ h : Fin (tauM hx), aVar (tauLam hx h.castSucc) (tauLam hx h.succ)) *
      ∏ t : Fin (tauLen hx), aVar (tauCMap hx t) (tauCMap hx (finRotate (tauLen hx) t)) =
      ∏ h : Fin x.m, aVar (x.lam h.castSucc) (x.lam h.succ) := by
  rcases domL_bounds hx with ⟨_, _, _, _⟩; have := tauM_add_tauLen hx
  let e := splitFinEquiv x.m (domL₁ hx).1 (tauLen hx) (by omega)
  refine prod_mul_prod_eq_prod_equiv e _ _ _ (fun h ↦ ?_) (fun t ↦ ?_)
  · have hh2 := h.2; by_cases hh : h.1 < (domL₁ hx).1
    · rw [tauLam_lt hx h.castSucc hh, ← show (⟨h.1, by omega⟩ : Fin x.m) = e (Sum.inl h) from
        Fin.ext (by dsimp; rw [splitFinEquiv_inl, ite_eq_left hh])]
      by_cases hh1 : h.1 + 1 < (domL₁ hx).1
      · rw [tauLam_lt hx h.succ hh1]; rfl
      · have hge : (domL₁ hx).1 ≤ h.succ.1 := by simp only [Fin.val_succ]; omega
        rw [tauLam_ge hx h.succ hge]
        change aVar _ (x.lam ⟨h.succ.1 + tauLen hx, _⟩) = aVar _ (x.lam ⟨h.1 + 1, _⟩)
        rw [show (⟨h.succ.1 + tauLen hx, by omega⟩ : Fin (x.m + 1)) = domL₂ hx from
            Fin.ext (by change h.succ.1 + tauLen hx = (domL₂ hx).1; simp; omega),
          show (⟨h.1 + 1, by omega⟩ : Fin (x.m + 1)) = domL₁ hx from
            Fin.ext (by dsimp; simp only [Fin.val_succ] at hge; omega), (domL_spec hx).1.2.1]; rfl
    · rw [tauLam_ge hx h.castSucc (not_lt.mp hh), tauLam_ge hx h.succ (by simp; omega),
        ← show (⟨h.1 + tauLen hx, by omega⟩ : Fin x.m) = e (Sum.inl h) from
          Fin.ext (by dsimp; rw [splitFinEquiv_inl, ite_eq_right hh])]
      exact congrArg₂ aVar (congrArg x.lam (Fin.ext (by simp)))
        (congrArg x.lam (Fin.ext (by simp; omega)))
  · have ht2 := t.2; rw [← show (⟨(domL₁ hx).1 + t.1, by omega⟩ : Fin x.m) = e (Sum.inr t) from
      Fin.ext rfl, tauCMap_finRotate hx t]; rfl

private lemma tauGen_fern_nu_prod {x : KElem d n u₀ uₙ α} (hx : x.InDomain)
    (s : Bool) (hs : s = true → (domL₂ hx).1 < x.m) :
    (∏ h : Fin (tauM hx), ∏ j : Fin (d - 1), aVar (tauLam hx h.castSucc) (tauNu hx s hs h j)) *
      ∏ t : Fin (tauLen hx), ∏ j : Fin (d - 1), aVar (tauCMap hx t) (tauFInr hx s hs t j) =
      ∏ h : Fin x.m, ∏ j : Fin (d - 1), aVar (x.lam h.castSucc) (x.nu h j) := by
  rcases domL_bounds hx with ⟨_, _, _, _⟩; have := tauM_add_tauLen hx
  refine prod_mul_prod_eq_prod_equiv (tauFinEquiv hx s hs) _ _ _ (fun h ↦ ?_) (fun t ↦ ?_)
  · dsimp only [tauNu]; refine congrArg (fun u ↦ ∏ j : Fin (d - 1),
        aVar u (x.nu (tauFinEquiv hx s hs (Sum.inl h)) j)) ?_
    have hh2 := h.2; by_cases hh : segCond s h.1 (domL₁ hx).1
    · have hle : h.1 ≤ (domL₁ hx).1 := by cases s <;> [exact hh.le; exact hh]
      rw [← show (⟨h.1, by omega⟩ : Fin x.m) = tauFinEquiv hx s hs (Sum.inl h) from
        Fin.ext (by dsimp; rw [tauFinEquiv_inl, ite_eq_left hh])]
      by_cases hlt : h.1 < (domL₁ hx).1
      · exact tauLam_lt hx h.castSucc hlt
      · rw [tauLam_ge hx h.castSucc (not_lt.mp hlt), show (⟨h.castSucc.1 + tauLen hx,
            by omega⟩ : Fin (x.m + 1)) = domL₂ hx from Fin.ext (by dsimp; omega),
          ← (domL_spec hx).1.2.1]; exact congrArg x.lam (Fin.ext (by dsimp; omega))
    · have hge : (domL₁ hx).1 ≤ h.1 := by cases s <;> change _ at hh <;> omega
      rw [← show (⟨h.1 + tauLen hx, by omega⟩ : Fin x.m) = tauFinEquiv hx s hs (Sum.inl h) from
        Fin.ext (by dsimp; rw [tauFinEquiv_inl, ite_eq_right hh]), tauLam_ge hx h.castSucc hge]; rfl
  · dsimp only [tauFInr]; refine congrArg (fun u ↦ ∏ j : Fin (d - 1),
        aVar u (x.nu (tauFinEquiv hx s hs (Sum.inr t)) j)) ?_; have ht2 := t.2
    by_cases ht : s = true ∧ t.1 = 0
    · rw [← show (⟨(domL₂ hx).1, hs ht.1⟩ : Fin x.m) = tauFinEquiv hx s hs (Sum.inr t) from
        Fin.ext (by dsimp; rw [tauFinEquiv_inr, ite_eq_left ht]; omega),
        tauCMap, show (⟨(domL₁ hx).1 + t.1, by omega⟩ : Fin (x.m + 1)) = domL₁ hx from
        Fin.ext (by dsimp; omega), (domL_spec hx).1.2.1]; rfl
    · rw [← show (⟨(domL₁ hx).1 + t.1, by omega⟩ : Fin x.m) = tauFinEquiv hx s hs (Sum.inr t) from
        Fin.ext (by dsimp; rw [tauFinEquiv_inr, ite_eq_right ht])]; rfl

private lemma tauGen_weight {x : KElem d n u₀ uₙ α} (hx : x.InDomain)
    (s : Bool) (hs : s = true → (domL₂ hx).1 < x.m) : (tauGen hx s hs).weight = -x.weight := by
  have hpos := (domL_bounds hx).2.2.2
  let P := ∏ t : Fin (tauLen hx), (aVar (tauCMap hx t) (tauCMap hx (finRotate (tauLen hx) t)) *
    ∏ j : Fin (d - 1), aVar (tauCMap hx t) (tauFInr hx s hs t j))
  have hfern : fernTerm d (tauLam hx) (tauNu hx s hs) * P = fernTerm d x.lam x.nu := by
    simp only [P, fernTerm, Finset.prod_mul_distrib]
    rw [mul_mul_mul_comm, tauGen_fern_lam_prod hx, tauGen_fern_nu_prod hx s hs]
  have hperm : permLabelWeight d (tauS hx) rfl (tauSigma hx) (tauRhoOf hx (tauFInr hx s hs)) =
      -(permLabelWeight d x.S rfl x.sigma x.rho) * P := by
    rw [tauRhoOf, permLabelWeight_elemToLabel, tauSigma,
      neg_one_pow_numCycles_permCongr_sumCongr_finRotate hpos]
    let g : tauS hx → CoeffRing n := fun s' ↦ aVar s'.1 (tauSigma hx s').1 * ∏ j : Fin (d - 1),
      aVar s'.1 ((Sum.elim (labelByElem x.S x.rho) (tauFInr hx s hs) ∘ (tauEquiv hx).symm) s' j)
    have hprod : (∏ s' : tauS hx, g s') =
        (∏ s₀ : x.S, aVar s₀.1 (x.sigma s₀).1 *
          ∏ j : Fin (d - 1), aVar s₀.1 (labelByElem x.S x.rho s₀ j)) * P :=
      (prod_mul_prod_eq_prod_equiv (tauEquiv hx) _ _ g
        (fun s₀ ↦ by dsimp [g]; rw [Equiv.symm_apply_apply, Sum.elim_inl, tauEquiv_inl,
          congrArg Subtype.val (tauSigma_inl hx s₀), tauEquiv_inl])
        (fun t ↦ by dsimp [g]; rw [Equiv.symm_apply_apply, Sum.elim_inr, tauEquiv_inr,
          congrArg Subtype.val (tauSigma_inr hx t), tauEquiv_inr])).symm
    change -((-1 : CoeffRing n) ^ numCycles x.sigma) * ∏ s', g s' = _
    rw [hprod]; conv_rhs => rw [← elemToLabel_labelByElem x.S x.rho, permLabelWeight_elemToLabel]
    ring
  dsimp only [KElem.weight, tauGen]; rw [hperm, ← hfern]; ring

/-! #### Core inverse map `invGen` (`Image → Domain`) -/

private noncomputable def imgH {y : KElem d n u₀ uₙ α} (hy : y.InImage) : Fin (y.m + 1) :=
  Classical.choose hy
private lemma imgH_spec {y : KElem d n u₀ uₙ α} (hy : y.InImage) :
    IsLastHit y.lam y.S (imgH hy) ∧ ∀ l₁ l₂ : Fin (y.m + 1), IsLastRep y.lam l₁ l₂ → l₁ < imgH hy :=
  Classical.choose_spec hy
private noncomputable def invB {y : KElem d n u₀ uₙ α} (hy : y.InImage) : y.S :=
  ⟨y.lam (imgH hy), (imgH_spec hy).1.1⟩
private noncomputable def invP {y : KElem d n u₀ uₙ α} (hy : y.InImage) : ℕ :=
  Function.minimalPeriod y.sigma (invB hy)
private lemma invP_pos {y : KElem d n u₀ uₙ α} (hy : y.InImage) : 0 < invP hy :=
  Function.minimalPeriod_pos_of_mem_periodicPts (y.sigma.injective.mem_periodicPts (invB hy))
private noncomputable def invCOrbit {y : KElem d n u₀ uₙ α} (hy : y.InImage)
    (t : Fin (invP hy)) : y.S := (y.sigma^[t.1]) (invB hy)
private lemma invCOrbit_inj {y : KElem d n u₀ uₙ α} (hy : y.InImage) :
    Function.Injective (invCOrbit hy) := fun a b h ↦
  Fin.ext (Function.iterate_injOn_Iio_minimalPeriod a.2 b.2 h)
private lemma invSigma_cOrbit {y : KElem d n u₀ uₙ α} (hy : y.InImage) (t : Fin (invP hy)) :
    y.sigma (invCOrbit hy t) = invCOrbit hy (finRotate (invP hy) t) := by
  rw [invCOrbit, ← Function.iterate_succ_apply' y.sigma t.1 (invB hy), invCOrbit,
    coe_finRotate_val_mod (invP_pos hy), Nat.succ_eq_add_one]
  exact Function.iterate_mod_minimalPeriod_eq.symm
private noncomputable def invCMap {y : KElem d n u₀ uₙ α} (hy : y.InImage)
    (t : Fin (invP hy)) : Fin n := (invCOrbit hy t).1
private lemma invCMap_inj {y : KElem d n u₀ uₙ α} (hy : y.InImage) :
    Function.Injective (invCMap hy) := fun _ _ h ↦ invCOrbit_inj hy (Subtype.ext h)
private noncomputable abbrev invC {y : KElem d n u₀ uₙ α} (hy : y.InImage) : Finset (Fin n) :=
  Finset.univ.image (invCMap hy)
private lemma invC_subset {y : KElem d n u₀ uₙ α} (hy : y.InImage) : invC hy ⊆ y.S :=
  fun _ ha ↦ by rcases Finset.mem_image.mp ha with ⟨t, -, rfl⟩; exact (invCOrbit hy t).2
private noncomputable abbrev invS {y : KElem d n u₀ uₙ α} (hy : y.InImage) : Finset (Fin n) :=
  y.S \ invC hy
private noncomputable abbrev invM {y : KElem d n u₀ uₙ α} (hy : y.InImage) : ℕ := y.m + invP hy
private lemma invHm {y : KElem d n u₀ uₙ α} (hy : y.InImage) : invM hy + (invS hy).card = n := by
  have hle := Finset.card_le_card (invC_subset hy)
  rw [Finset.card_image_of_injective _ (invCMap_inj hy), Finset.card_fin] at hle
  rw [Finset.card_sdiff_of_subset (invC_subset hy),
    Finset.card_image_of_injective _ (invCMap_inj hy), Finset.card_fin]
  have := y.hm; dsimp [invM]; omega
private noncomputable def invEquiv {y : KElem d n u₀ uₙ α} (hy : y.InImage) :
    invS hy ⊕ Fin (invP hy) ≃ y.S :=
  (sumFinEquivOfDisjoint (invS hy) (invCMap hy) (invCMap_inj hy) Finset.sdiff_disjoint).trans
    (Equiv.subtypeEquivRight fun _ ↦ by
      change _ ∈ invS hy ∪ invC hy ↔ _; rw [Finset.sdiff_union_of_subset (invC_subset hy)])
private lemma invEquiv_inr {y : KElem d n u₀ uₙ α} (hy : y.InImage) (t : Fin (invP hy)) :
    invEquiv hy (Sum.inr t) = invCOrbit hy t := Subtype.ext rfl

private lemma invC_mem_sigma_iff {y : KElem d n u₀ uₙ α} (hy : y.InImage) (a : y.S) :
    (y.sigma a).1 ∈ invC hy ↔ a.1 ∈ invC hy := by
  simp only [invC, invCMap, Finset.mem_image, Finset.mem_univ, true_and]; constructor
  · rintro ⟨t, ht⟩
    exact ⟨(finRotate (invP hy)).symm t, congrArg Subtype.val (y.sigma.injective (by
      rw [invSigma_cOrbit, (finRotate (invP hy)).apply_symm_apply]
      exact Subtype.ext ht.symm)).symm⟩
  · rintro ⟨t, ht⟩; exact ⟨finRotate (invP hy) t, by
      rw [← invSigma_cOrbit, show invCOrbit hy t = a from Subtype.ext ht]⟩

private noncomputable def invSigma {y : KElem d n u₀ uₙ α} (hy : y.InImage) :
    Equiv.Perm (invS hy) where
  toFun s := ⟨(y.sigma ⟨s.1, Finset.sdiff_subset s.2⟩).1, Finset.mem_sdiff.mpr
    ⟨(y.sigma _).2, mt (invC_mem_sigma_iff hy _).mp (Finset.mem_sdiff.mp s.2).2⟩⟩
  invFun s := ⟨(y.sigma.symm ⟨s.1, Finset.sdiff_subset s.2⟩).1, Finset.mem_sdiff.mpr
    ⟨(y.sigma.symm _).2, fun hm ↦ (Finset.mem_sdiff.mp s.2).2 (by
      simpa using (invC_mem_sigma_iff hy (y.sigma.symm ⟨s.1, Finset.sdiff_subset s.2⟩)).mpr hm)⟩⟩
  left_inv s := Subtype.ext (by
    dsimp; exact congrArg Subtype.val (y.sigma.symm_apply_apply ⟨s.1, Finset.sdiff_subset s.2⟩))
  right_inv s := Subtype.ext (by
    dsimp; exact congrArg Subtype.val (y.sigma.apply_symm_apply ⟨s.1, Finset.sdiff_subset s.2⟩))

private noncomputable def invLam {y : KElem d n u₀ uₙ α} (hy : y.InImage)
    (i : Fin (invM hy + 1)) : Fin n :=
  if _ : i.1 < (imgH hy).1 then y.lam ⟨i.1, by dsimp [invM] at i; have := i.2; omega⟩
  else if _ : i.1 < (imgH hy).1 + invP hy then invCMap hy ⟨i.1 - (imgH hy).1, by omega⟩
  else y.lam ⟨i.1 - invP hy, by dsimp [invM] at i; have := i.2; omega⟩
private lemma invLam_lt {y : KElem d n u₀ uₙ α} (hy : y.InImage) (i : Fin (invM hy + 1))
    (hi : i.1 < (imgH hy).1) :
    invLam hy i = y.lam ⟨i.1, by dsimp [invM] at i; have := i.2; omega⟩ := dite_eq_left hi
private lemma invLam_mid {y : KElem d n u₀ uₙ α} (hy : y.InImage) (i : Fin (invM hy + 1))
    (h1 : (imgH hy).1 ≤ i.1) (h2 : i.1 < (imgH hy).1 + invP hy) :
    invLam hy i = invCMap hy ⟨i.1 - (imgH hy).1, by omega⟩ := by
  dsimp only [invLam]; rw [dite_eq_right (not_lt.mpr h1), dite_eq_left h2]
private lemma invLam_ge {y : KElem d n u₀ uₙ α} (hy : y.InImage) (i : Fin (invM hy + 1))
    (h2 : (imgH hy).1 + invP hy ≤ i.1) :
    invLam hy i = y.lam ⟨i.1 - invP hy, by dsimp [invM] at i; have := i.2; omega⟩ := by
  have := invP_pos hy; dsimp only [invLam]
  rw [dite_eq_right (by omega), dite_eq_right (not_lt.mpr h2)]
private lemma invLam_zero {y : KElem d n u₀ uₙ α} (hy : y.InImage) : invLam hy 0 = u₀ := by
  have hp := invP_pos hy
  by_cases h1 : (0 : Fin (invM hy + 1)).1 < (imgH hy).1
  · exact (invLam_lt hy 0 h1).trans y.hlam0
  · simp only [Fin.val_zero] at h1; have h0 : (imgH hy).1 = 0 := by omega
    rw [invLam_mid hy 0 (by simp [h0]) (by simp [h0, hp]),
      show (⟨(0 : Fin (invM hy + 1)).1 - (imgH hy).1, by simp [h0, hp]⟩ : Fin (invP hy)) =
        ⟨0, hp⟩ from Fin.ext (by simp [h0]), invCMap, invCOrbit, Function.iterate_zero_apply]
    exact (congrArg y.lam (Fin.ext h0)).trans y.hlam0
private lemma invLam_last {y : KElem d n u₀ uₙ α} (hy : y.InImage) :
    invLam hy (Fin.last (invM hy)) = uₙ := by
  have hm : (imgH hy).1 ≤ y.m := Nat.lt_succ_iff.mp (imgH hy).2
  rw [invLam_ge hy _ (by simp [invM]; omega), show (⟨(Fin.last (invM hy)).1 - invP hy,
    by simp [invM]⟩ : Fin (y.m + 1)) = Fin.last y.m from Fin.ext (by simp [invM]), y.hlamLast]

private lemma inv_isLastRep {y : KElem d n u₀ uₙ α} (hy : y.InImage) :
    IsLastRep (invLam hy) ⟨(imgH hy).1, by dsimp [invM]; have := (imgH hy).2; omega⟩
      ⟨(imgH hy).1 + invP hy, by dsimp [invM]; have := (imgH hy).2; omega⟩ := by
  have hm : (imgH hy).1 ≤ y.m := Nat.lt_succ_iff.mp (imgH hy).2; have hp := invP_pos hy
  refine ⟨Fin.lt_def.mpr (by dsimp; omega), ?_, fun i j hi hij heq ↦ ?_⟩
  · rw [invLam_mid hy _ le_rfl (by dsimp; omega), invLam_ge hy _ le_rfl,
      show (⟨(imgH hy).1 - (imgH hy).1, by omega⟩ : Fin (invP hy)) = ⟨0, hp⟩ from
        Fin.ext (by dsimp; omega),
      show (⟨(imgH hy).1 + invP hy - invP hy, by omega⟩ : Fin (y.m + 1)) = imgH hy from
        Fin.ext (by dsimp; omega)]; rfl
  · have hi_gt : (imgH hy).1 < i.1 := Fin.lt_def.mp hi
    have hij_lt : i.1 < j.1 := Fin.lt_def.mp hij; have hj2 := j.2; dsimp [invM] at hj2
    by_cases hi2 : i.1 < (imgH hy).1 + invP hy
    · rw [invLam_mid hy i hi_gt.le hi2] at heq
      by_cases hj2' : j.1 < (imgH hy).1 + invP hy
      · rw [invLam_mid hy j (hi_gt.le.trans hij_lt.le) hj2'] at heq
        have hval := congrArg Fin.val (invCMap_inj hy heq); dsimp at hval; omega
      · rw [invLam_ge hy j (not_lt.mp hj2')] at heq
        by_cases hj_eq : j.1 = (imgH hy).1 + invP hy
        · rw [show (⟨j.1 - invP hy, by omega⟩ : Fin (y.m + 1)) = imgH hy from
              Fin.ext (by dsimp; omega),
            ← show invCMap hy ⟨0, hp⟩ = y.lam (imgH hy) from rfl] at heq
          have hval := congrArg Fin.val (invCMap_inj hy heq); dsimp at hval; omega
        · have hmem : y.lam ⟨j.1 - invP hy, by omega⟩ ∈ y.S := by
            rw [← heq]; exact (invCOrbit hy _).2
          exact absurd hmem ((imgH_spec hy).1.2 _ (Fin.lt_def.mpr (by dsimp; omega)))
    · rw [invLam_ge hy i (not_lt.mp hi2), invLam_ge hy j (by omega)] at heq
      let i' : Fin (y.m + 1) := ⟨i.1 - invP hy, by omega⟩
      let j' : Fin (y.m + 1) := ⟨j.1 - invP hy, by omega⟩
      have hij' : i' < j' := Fin.lt_def.mpr (by dsimp [i', j']; omega)
      by_cases hi_eq : i.1 = (imgH hy).1 + invP hy
      · have hmem : y.lam j' ∈ y.S := by
          change y.lam i' = y.lam j' at heq
          rw [← heq, show i' = imgH hy from Fin.ext (by dsimp [i']; omega)]
          exact (imgH_spec hy).1.1
        exact absurd hmem ((imgH_spec hy).1.2 j' (Fin.lt_def.mpr (by dsimp [j']; omega)))
      · rcases exists_isLastRep_of_not_injective (fun hinj ↦ hij'.ne (hinj heq)) with ⟨l₁, l₂, hl⟩
        exact absurd heq (hl.2.2 i' j' ((imgH_spec hy).2 l₁ l₂ hl |>.trans
          (Fin.lt_def.mpr (by dsimp [i']; omega))) hij')

private noncomputable def invRho {y : KElem d n u₀ uₙ α} (hy : y.InImage) :
    LevelLabeling d n (invS hy).card :=
  elemToLabel (invS hy) fun s ↦ labelByElem y.S y.rho ⟨s.1, Finset.sdiff_subset s.2⟩
private lemma levelCount_invRho {y : KElem d n u₀ uₙ α} (hy : y.InImage) (r : Fin n) :
    levelCount (invRho hy) r + ∑ t : Fin (invP hy),
      (Finset.univ.filter fun j : Fin (d - 1) ↦
        labelByElem y.S y.rho (invCOrbit hy t) j = r).card = levelCount y.rho r := by
  rw [invRho, levelCount_elemToLabel]
  conv_rhs => rw [← elemToLabel_labelByElem y.S y.rho, levelCount_elemToLabel]
  exact sum_add_sum_eq_sum_equiv (invEquiv hy) _ _ _ (fun _ ↦ rfl) fun t ↦
    congrArg Finset.card (Finset.filter_congr fun _ _ ↦ by rw [invEquiv_inr])

private noncomputable def invFinEquiv {y : KElem d n u₀ uₙ α} (hy : y.InImage)
    (s : Bool) (hs : s = true → (imgH hy).1 < y.m) : Fin y.m ⊕ Fin (invP hy) ≃ Fin (invM hy) :=
  (Equiv.sumCongr (Fin.castOrderIso (by dsimp [invM]; omega)).toEquiv (Equiv.refl _)).trans
    (segFinEquiv (invM hy) (imgH hy).1 (invP hy) s (by
      have := Nat.lt_succ_iff.mp (imgH hy).2; dsimp [invM]
      cases s; exacts [by omega, by have := hs rfl; omega]))
private lemma invFinEquiv_inl {y : KElem d n u₀ uₙ α} (hy : y.InImage) (s : Bool)
    (hs : s = true → (imgH hy).1 < y.m) (i : Fin y.m) :
    (invFinEquiv hy s hs (Sum.inl i)).1 =
      if segCond s i.1 (imgH hy).1 then i.1 else i.1 + invP hy := by
  simp only [invFinEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
    RelIso.coe_fn_toEquiv, segFinEquiv_inl]; rfl
private lemma invFinEquiv_inr {y : KElem d n u₀ uₙ α} (hy : y.InImage) (s : Bool)
    (hs : s = true → (imgH hy).1 < y.m) (t : Fin (invP hy)) :
    (invFinEquiv hy s hs (Sum.inr t)).1 =
      if s = true ∧ t.1 = 0 then (imgH hy).1 + invP hy else (imgH hy).1 + t.1 := by
  simp only [invFinEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.refl_apply, segFinEquiv_inr]

private noncomputable def invNu {y : KElem d n u₀ uₙ α} (hy : y.InImage)
    (s : Bool) (hs : s = true → (imgH hy).1 < y.m) : LevelLabeling d n (invM hy) :=
  Sum.elim y.nu (fun t ↦ labelByElem y.S y.rho (invCOrbit hy t)) ∘ (invFinEquiv hy s hs).symm

private lemma invHcount {y : KElem d n u₀ uₙ α} (hy : y.InImage)
    (s : Bool) (hs : s = true → (imgH hy).1 < y.m) (r : Fin n) :
    levelCount (invNu hy s hs) r + levelCount (invRho hy) r = α r := by
  have hnu : levelCount (invNu hy s hs) r = levelCount y.nu r + ∑ t : Fin (invP hy),
      (Finset.univ.filter fun j : Fin (d - 1) ↦
        labelByElem y.S y.rho (invCOrbit hy t) j = r).card := by
    rw [levelCount_eq_sum (invNu hy s hs), levelCount_eq_sum y.nu]
    refine (sum_add_sum_eq_sum_equiv (invFinEquiv hy s hs) _ _ _ (fun i ↦ ?_) (fun t ↦ ?_)).symm <;>
      simp [invNu]
  rw [hnu, add_assoc, add_comm (∑ t, _), levelCount_invRho]; exact y.hcount r

private noncomputable def invGen {y : KElem d n u₀ uₙ α} (hy : y.InImage)
    (s : Bool) (hs : s = true → (imgH hy).1 < y.m) : KElem d n u₀ uₙ α :=
  ⟨invM hy, invS hy, invHm hy, invLam hy, invLam_zero hy, invLam_last hy, invNu hy s hs,
    invSigma hy, invRho hy, invHcount hy s hs⟩
private noncomputable def invTau₁ {y : KElem d n u₀ uₙ α} (hy : y.InImage) : KElem d n u₀ uₙ α :=
  invGen hy false (fun h ↦ absurd h Bool.false_ne_true)
private noncomputable def invTau₂ {y : KElem d n u₀ uₙ α} (hy : y.InImage) : KElem d n u₀ uₙ α :=
  invGen hy (decide ((imgH hy).1 < y.m)) (fun h ↦ of_decide_eq_true h)

private lemma invGen_inDomain {y : KElem d n u₀ uₙ α} (hy : y.InImage)
    (s : Bool) (hs : s = true → (imgH hy).1 < y.m) : (invGen hy s hs).InDomain := by
  have hm_le : (imgH hy).1 ≤ y.m := Nat.lt_succ_iff.mp (imgH hy).2; have hp := invP_pos hy
  have him : invM hy = y.m + invP hy := rfl
  have hm : (invGen hy s hs).m = invM hy := rfl
  refine ⟨⟨(imgH hy).1, by omega⟩, ⟨(imgH hy).1 + invP hy, by omega⟩,
    inv_isLastRep hy, fun h hh ↦ ?_⟩
  by_contra hnot; have hle : (imgH hy).1 ≤ h.1 := not_lt.mp hnot
  have hmem : invLam hy h ∈ invS hy := hh.1
  by_cases hh2 : h.1 < (imgH hy).1 + invP hy
  · rw [invLam_mid hy h hle hh2] at hmem
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · rw [invLam_ge hy h (not_lt.mp hh2)] at hmem
    by_cases hh_eq : h.1 = (imgH hy).1 + invP hy
    · have hh2' : h.1 < invM hy + 1 := hm ▸ h.2
      rw [show (⟨h.1 - invP hy, by omega⟩ : Fin (y.m + 1)) = imgH hy from
        Fin.ext (by dsimp; omega), show y.lam (imgH hy) = invCMap hy ⟨0, hp⟩ from rfl] at hmem
      exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · exact absurd (Finset.mem_sdiff.mp hmem).1
        ((imgH_spec hy).1.2 _ (Fin.lt_def.mpr (by dsimp; omega)))
private lemma invTau₁_inDomain {y : KElem d n u₀ uₙ α} (hy : y.InImage) : (invTau₁ hy).InDomain :=
  invGen_inDomain hy _ _
private lemma invTau₂_inDomain {y : KElem d n u₀ uₙ α} (hy : y.InImage) : (invTau₂ hy).InDomain :=
  invGen_inDomain hy _ _

/-! #### Roundtrip proofs (`invGen (tauGen x) = x` and `tauGen (invGen y) = y`) -/

private lemma tauGen_imgH_eq {x : KElem d n u₀ uₙ α} (hx : x.InDomain)
    (s : Bool) (hs : s = true → (domL₂ hx).1 < x.m) (hy : (tauGen hx s hs).InImage) :
    (imgH hy).1 = (domL₁ hx).1 :=
  congrArg Fin.val (isLastHit_unique (imgH_spec hy).1 (tau_isLastHit hx))

private lemma tauGen_sigma_pow {x : KElem d n u₀ uₙ α} (hx : x.InDomain)
    (s : Bool) (hs : s = true → (domL₂ hx).1 < x.m) (hy : (tauGen hx s hs).InImage) (k : ℕ) :
    (((tauGen hx s hs).sigma^[k]) (invB hy)).1 =
      (tauEquiv hx (Sum.inr ((finRotate (tauLen hx) ^ k) ⟨0, (domL_bounds hx).2.2.2⟩))).1 := by
  rcases domL_bounds hx with ⟨_, _, _, hpos⟩; have := tauM_add_tauLen hx
  induction k with
  | zero =>
    rw [Function.iterate_zero_apply, pow_zero, Equiv.Perm.one_apply, tauEquiv_inr,
      show (invB hy).1 = tauLam hx ⟨(domL₁ hx).1, by omega⟩ from
        congrArg (tauLam hx) (Fin.ext (tauGen_imgH_eq hx s hs hy)),
      tauLam_ge hx _ le_rfl, show (⟨(domL₁ hx).1 + tauLen hx, by omega⟩ : Fin (x.m + 1)) =
        domL₂ hx from Fin.ext (by dsimp; omega), ← (domL_spec hx).1.2.1]; rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', Equiv.Perm.mul_apply]
    change ((tauSigma hx) (((tauGen hx s hs).sigma^[k]) (invB hy))).1 = _
    rw [show ((tauGen hx s hs).sigma^[k]) (invB hy) = tauEquiv hx
      (Sum.inr ((finRotate (tauLen hx) ^ k) ⟨0, hpos⟩)) from Subtype.ext ih, tauSigma_inr]

private lemma tauGen_invP_eq {x : KElem d n u₀ uₙ α} (hx : x.InDomain)
    (s : Bool) (hs : s = true → (domL₂ hx).1 < x.m) (hy : (tauGen hx s hs).InImage) :
    invP hy = tauLen hx := by
  have hpos := (domL_bounds hx).2.2.2; have h0 := tauGen_sigma_pow hx s hs hy 0
  rw [Function.iterate_zero_apply, pow_zero, Equiv.Perm.one_apply, tauEquiv_inr] at h0
  have hper : Function.IsPeriodicPt (tauGen hx s hs).sigma (tauLen hx) (invB hy) :=
    Subtype.ext (by
      rw [tauGen_sigma_pow hx s hs hy, tauEquiv_inr, h0, tauCMap, tauCMap]
      exact congrArg x.lam (Fin.ext (by
        dsimp; rw [finRotate_pow_zero_val hpos, Nat.mod_self]; omega)))
  refine le_antisymm (hper.minimalPeriod_le hpos) ?_; by_contra hlt
  have hlt' := not_le.mp hlt; have heq := tauGen_sigma_pow hx s hs hy (invP hy)
  rw [show ((tauGen hx s hs).sigma^[invP hy]) (invB hy) = invB hy from
    Function.iterate_minimalPeriod, h0, tauEquiv_inr] at heq
  have hinj := congrArg Fin.val (tauCMap_inj hx heq.symm)
  rw [finRotate_pow_zero_val hpos, Nat.mod_eq_of_lt hlt'] at hinj
  exact absurd hinj (invP_pos hy).ne'

private lemma tauGen_invCOrbit_eq {x : KElem d n u₀ uₙ α} (hx : x.InDomain)
    (s : Bool) (hs : s = true → (domL₂ hx).1 < x.m) (hy : (tauGen hx s hs).InImage)
    (t : Fin (invP hy)) :
    (invCOrbit hy t).1 = tauCMap hx (t.cast (tauGen_invP_eq hx s hs hy)) := by
  have hpos := (domL_bounds hx).2.2.2; have hp := tauGen_invP_eq hx s hs hy
  rw [invCOrbit, tauGen_sigma_pow hx s hs hy, tauEquiv_inr]
  exact congrArg (tauCMap hx) (Fin.ext (by
    dsimp; rw [finRotate_pow_zero_val hpos, Nat.mod_eq_of_lt (by have := t.2; omega)]))

private lemma invGen_tauGen {x : KElem d n u₀ uₙ α} (hx : x.InDomain)
    {s s' : Bool} (hs : s = true → (domL₂ hx).1 < x.m) (hy : (tauGen hx s hs).InImage)
    (hs' : s' = true → (imgH hy).1 < (tauGen hx s hs).m) (hseq : s = s') :
    invGen hy s' hs' = x := by
  subst hseq; rcases domL_bounds hx with ⟨hl12, hm_le, hlen, hpos⟩; have := tauM_add_tauLen hx
  have hh := tauGen_imgH_eq hx s hs hy; have hp := tauGen_invP_eq hx s hs hy
  have hc := tauGen_invCOrbit_eq hx s hs hy
  have hC : invC hy = Finset.univ.image (tauCMap hx) := by
    ext a; simp only [invCMap, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨t, h⟩ ↦ ⟨t.cast hp, h ▸ (hc t).symm⟩,
      fun ⟨t, h⟩ ↦ ⟨t.cast hp.symm, h ▸ hc (t.cast hp.symm)⟩⟩
  have hS : (invGen hy s hs').S = x.S := by
    change tauS hx \ invC hy = x.S; rw [hC, Finset.union_sdiff_cancel_right (tauDisjoint hx)]
  have hm_tau : (tauGen hx s hs).m = tauM hx := rfl
  have hm_inv : (invGen hy s hs').m = invM hy := rfl
  have him : invM hy = (tauGen hx s hs).m + invP hy := rfl
  refine KElem.ext (by omega) hS (fun ⟨i, hi⟩ ↦ ?_) (fun ⟨i, hi⟩ ↦ ?_) (fun s₀ ↦ ?_) (fun i ↦ ?_)
  · have hi2 : i < invM hy + 1 := hm_inv ▸ hi; change invLam hy ⟨i, hi2⟩ = _
    by_cases h1 : i < (imgH hy).1
    · rw [invLam_lt hy ⟨i, hi2⟩ h1]; exact tauLam_lt hx ⟨i, by omega⟩ (by dsimp; omega)
    · by_cases h2 : i < (imgH hy).1 + invP hy
      · rw [invLam_mid hy ⟨i, hi2⟩ (not_lt.mp h1) h2, invCMap, hc]
        exact congrArg x.lam (Fin.ext (by dsimp; omega))
      · rw [invLam_ge hy ⟨i, hi2⟩ (not_lt.mp h2)]
        change tauLam hx ⟨i - invP hy, by omega⟩ = _
        rw [tauLam_ge hx ⟨i - invP hy, by omega⟩ (by dsimp; omega)]
        exact congrArg x.lam (Fin.ext (by dsimp; omega))
  · have hi2 : i < invM hy := hm_inv ▸ hi; change invNu hy s hs' ⟨i, hi2⟩ = _
    have hz := (invFinEquiv hy s hs').apply_symm_apply ⟨i, hi2⟩
    cases hq : (invFinEquiv hy s hs').symm ⟨i, hi2⟩ with
    | inl j =>
      have hj : i = (invFinEquiv hy s hs' (Sum.inl j)).1 :=
        (congrArg Fin.val hz).symm.trans (by rw [hq])
      simp only [invNu, Function.comp_apply, hq, Sum.elim_inl]; refine congrArg x.nu (Fin.ext ?_)
      change (tauFinEquiv hx s hs (Sum.inl ⟨j.1, j.2⟩)).1 = i
      rw [tauFinEquiv_inl, hj, invFinEquiv_inl, hh, hp]
    | inr t =>
      have ht : i = (invFinEquiv hy s hs' (Sum.inr t)).1 :=
        (congrArg Fin.val hz).symm.trans (by rw [hq])
      simp only [invNu, Function.comp_apply, hq, Sum.elim_inr]
      have hmem : (invCOrbit hy t).1 ∈ tauS hx := (invCOrbit hy t).2
      have hcorb : (⟨(invCOrbit hy t).1, hmem⟩ : tauS hx) =
          tauEquiv hx (Sum.inr (t.cast hp)) := Subtype.ext (by rw [tauEquiv_inr, hc])
      change labelByElem (tauS hx) (tauRhoOf hx (tauFInr hx s hs)) ⟨(invCOrbit hy t).1, hmem⟩ = _
      rw [hcorb, tauRhoOf, labelByElem_elemToLabel, Function.comp_apply,
        Equiv.symm_apply_apply, Sum.elim_inr]; refine congrArg x.nu (Fin.ext ?_)
      have htv : (t.cast hp).1 = t.1 := rfl
      change (tauFinEquiv hx s hs (Sum.inr (t.cast hp))).1 = i
      rw [tauFinEquiv_inr, ht, invFinEquiv_inr, hh, htv]; split_ifs <;> omega
  · have hm : s₀.1 ∈ invS hy := s₀.2
    change (tauSigma hx ⟨s₀.1, Finset.sdiff_subset hm⟩).1 = _
    have hq : (⟨s₀.1, Finset.sdiff_subset hm⟩ : tauS hx) =
        tauEquiv hx (Sum.inl ⟨s₀.1, hS ▸ s₀.2⟩) := rfl
    rw [hq, congrArg Subtype.val (tauSigma_inl hx _), tauEquiv_inl]
  · change invRho hy i = _; refine elemToLabel_congr_eq hS _ x.rho (fun s₀ ↦ ?_) i
    have hm : s₀.1 ∈ invS hy := s₀.2
    have hq : (⟨s₀.1, Finset.sdiff_subset hm⟩ : tauS hx) =
        tauEquiv hx (Sum.inl ⟨s₀.1, hS ▸ s₀.2⟩) := rfl
    change labelByElem (tauS hx) (tauRhoOf hx (tauFInr hx s hs))
        ⟨s₀.1, Finset.sdiff_subset hm⟩ = _
    rw [hq, tauRhoOf, labelByElem_elemToLabel, Function.comp_apply,
      Equiv.symm_apply_apply, Sum.elim_inl]

private lemma invGen_domL_eq {y : KElem d n u₀ uₙ α} (hy : y.InImage)
    (s : Bool) (hs : s = true → (imgH hy).1 < y.m) (hx : (invGen hy s hs).InDomain) :
    (domL₁ hx).1 = (imgH hy).1 ∧ (domL₂ hx).1 = (imgH hy).1 + invP hy ∧ tauLen hx = invP hy := by
  have hm_le : (imgH hy).1 ≤ y.m := Nat.lt_succ_iff.mp (imgH hy).2
  have him : (invGen hy s hs).m = y.m + invP hy := rfl
  rcases (domL_spec hx).1.unique (inv_isLastRep hy : IsLastRep (invGen hy s hs).lam
    ⟨(imgH hy).1, by omega⟩ ⟨(imgH hy).1 + invP hy, by omega⟩) with ⟨hl1, hl2⟩
  have h1 := congrArg Fin.val hl1; have h2 := congrArg Fin.val hl2
  dsimp at h1 h2; exact ⟨h1, h2, by dsimp [tauLen]; omega⟩

private lemma tauGen_invGen {y : KElem d n u₀ uₙ α} (hy : y.InImage)
    {s s' : Bool} (hs : s = true → (imgH hy).1 < y.m) (hx : (invGen hy s hs).InDomain)
    (hs' : s' = true → (domL₂ hx).1 < (invGen hy s hs).m) (hseq : s = s') :
    tauGen hx s' hs' = y := by
  subst hseq; rcases invGen_domL_eq hy s hs hx with ⟨h1, _, hlen⟩
  have hm_le : (imgH hy).1 ≤ y.m := Nat.lt_succ_iff.mp (imgH hy).2
  have hp := invP_pos hy; have := tauM_add_tauLen hx
  have hm_inv : (invGen hy s hs).m = invM hy := rfl
  have him : invM hy = y.m + invP hy := rfl
  have hm_tau : (tauGen hx s hs').m = tauM hx := rfl
  have hilam : ∀ j : Fin ((invGen hy s hs).m + 1),
      (invGen hy s hs).lam j = invLam hy ⟨j.1, hm_inv ▸ j.2⟩ := fun _ ↦ rfl
  have hc : ∀ t : Fin (tauLen hx), tauCMap hx t = invCMap hy (t.cast hlen) := fun t ↦ by
    have ht2 := t.2; change (invGen hy s hs).lam ⟨(domL₁ hx).1 + t.1, _⟩ = _
    rw [hilam, invLam_mid hy ⟨(domL₁ hx).1 + t.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
    exact congrArg (invCMap hy) (Fin.ext (by simp; omega))
  have hC : Finset.univ.image (tauCMap hx) = invC hy := by
    ext a; simp only [invC, invCMap, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨t, h⟩ ↦ ⟨t.cast hlen, h ▸ (hc t).symm⟩,
      fun ⟨t, h⟩ ↦ ⟨t.cast hlen.symm, h ▸ hc (t.cast hlen.symm)⟩⟩
  have hS : (tauGen hx s hs').S = y.S := by
    change invS hy ∪ Finset.univ.image (tauCMap hx) = y.S
    rw [hC, Finset.sdiff_union_of_subset (invC_subset hy)]
  have hm : (tauGen hx s hs').m = y.m := by dsimp [tauM] at *; omega
  refine KElem.ext hm hS (fun ⟨i, hi⟩ ↦ ?_) (fun ⟨i, hi⟩ ↦ ?_) (fun s₀ ↦ ?_) (fun i ↦ ?_)
  · have hi2 : i < tauM hx + 1 := hm_tau ▸ hi; change tauLam hx ⟨i, hi2⟩ = _
    by_cases hi1 : i < (domL₁ hx).1
    · exact (tauLam_lt hx ⟨i, hi2⟩ hi1).trans (hilam _ |>.trans (invLam_lt hy _ (by dsimp; omega)))
    · rw [tauLam_ge hx ⟨i, hi2⟩ (not_lt.mp hi1), hilam,
        invLam_ge hy ⟨i + tauLen hx, by omega⟩ (by dsimp; omega)]
      exact congrArg y.lam (Fin.ext (by dsimp; omega))
  · have hi2 : i < tauM hx := hm_tau ▸ hi; change tauNu hx s hs' ⟨i, hi2⟩ = _
    have hval : (tauFinEquiv hx s hs' (Sum.inl ⟨i, hi2⟩)).1 =
        (invFinEquiv hy s hs (Sum.inl ⟨i, by omega⟩)).1 := by
      rw [tauFinEquiv_inl, invFinEquiv_inl, h1, hlen]
    dsimp only [tauNu]; change (invGen hy s hs).nu (tauFinEquiv hx s hs' (Sum.inl ⟨i, hi2⟩)) = _
    rw [show (tauFinEquiv hx s hs' (Sum.inl ⟨i, hi2⟩) : Fin (invGen hy s hs).m) =
      invFinEquiv hy s hs (Sum.inl ⟨i, by omega⟩) from Fin.ext hval]
    change invNu hy s hs (invFinEquiv hy s hs (Sum.inl ⟨i, by omega⟩)) = _
    simp only [invNu, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]; rfl
  · change (tauSigma hx s₀).1 = _
    have hs_eq : s₀ = tauEquiv hx ((tauEquiv hx).symm s₀) :=
      ((tauEquiv hx).apply_symm_apply _).symm
    cases hz : (tauEquiv hx).symm s₀ with
    | inl s₁ =>
      conv_lhs => rw [hs_eq, hz]
      rw [congrArg Subtype.val (tauSigma_inl hx _), tauEquiv_inl]
      change (invSigma hy s₁).1 = _; dsimp only [invSigma, Equiv.coe_fn_mk]
      rw [show (⟨s₁.1, Finset.sdiff_subset s₁.2⟩ : y.S) = ⟨s₀.1, hS ▸ s₀.2⟩ from
        Subtype.ext (by rw [← tauEquiv_inl hx s₁, ← hz, ← hs_eq])]
    | inr t =>
      conv_lhs => rw [hs_eq, hz]
      rw [congrArg Subtype.val (tauSigma_inr hx _), tauEquiv_inr, hc]
      have hrot : (finRotate (tauLen hx) t).cast hlen = finRotate (invP hy) (t.cast hlen) :=
        Fin.ext (by rw [Fin.val_cast, coe_finRotate_val_mod (by omega), coe_finRotate_val_mod hp,
          Fin.val_cast]; exact congrArg ((t.1 + 1) % ·) hlen)
      change (invCOrbit hy ((finRotate (tauLen hx) t).cast hlen)).1 = _
      rw [hrot, ← invSigma_cOrbit, show invCOrbit hy (t.cast hlen) = ⟨s₀.1, hS ▸ s₀.2⟩ from
        Subtype.ext (by rw [show (invCOrbit hy (t.cast hlen)).1 = invCMap hy (t.cast hlen)
          from rfl, ← hc t, ← tauEquiv_inr hx t, ← hz, ← hs_eq])]
  · change tauRhoOf hx (tauFInr hx s hs') i = _
    refine elemToLabel_congr_eq hS _ y.rho (fun s₁ ↦ ?_) i
    have hs_eq : s₁ = tauEquiv hx ((tauEquiv hx).symm s₁) :=
      ((tauEquiv hx).apply_symm_apply _).symm
    change Sum.elim _ _ ((tauEquiv hx).symm s₁) = _
    cases hz : (tauEquiv hx).symm s₁ with
    | inl s₀ =>
      simp only [Sum.elim_inl]; change labelByElem (invS hy) (invRho hy) ⟨s₀.1, s₀.2⟩ = _
      rw [invRho, labelByElem_elemToLabel]
      exact congrArg (labelByElem y.S y.rho)
        (Subtype.ext (by rw [← tauEquiv_inl hx s₀, ← hz, ← hs_eq]))
    | inr t =>
      simp only [Sum.elim_inr]
      have hcorb : (invCOrbit hy (t.cast hlen)).1 = s₁.1 := by
        rw [show (invCOrbit hy (t.cast hlen)).1 = invCMap hy (t.cast hlen) from rfl,
          ← hc t, ← tauEquiv_inr hx t, ← hz, ← hs_eq]
      have hval : (tauFinEquiv hx s hs' (Sum.inr t)).1 =
          (invFinEquiv hy s hs (Sum.inr (t.cast hlen))).1 := by
        have htv : (t.cast hlen).1 = t.1 := rfl
        rw [tauFinEquiv_inr, invFinEquiv_inr, htv, h1]; split_ifs <;> omega
      dsimp only [tauFInr]; change (invGen hy s hs).nu (tauFinEquiv hx s hs' (Sum.inr t)) = _
      rw [show (tauFinEquiv hx s hs' (Sum.inr t) : Fin (invGen hy s hs).m) =
        invFinEquiv hy s hs (Sum.inr (t.cast hlen)) from Fin.ext hval]
      change invNu hy s hs (invFinEquiv hy s hs (Sum.inr (t.cast hlen))) = _
      simp only [invNu, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
      exact congrArg (labelByElem y.S y.rho) (Subtype.ext hcorb)

private lemma invTau₂_tau₂ {x : KElem d n u₀ uₙ α} (hx : x.InDomain) :
    invTau₂ (tau₂_inImage hx) = x := by
  let hy := tau₂_inImage hx
  have hh_eq : (imgH hy).1 = (domL₁ hx).1 := tauGen_imgH_eq hx _ _ hy
  rcases domL_bounds hx with ⟨_, _, _, _⟩; have := tauM_add_tauLen hx
  have hm_tau : (tau₂ hx).m = tauM hx := rfl
  refine invGen_tauGen hx _ hy _ ?_
  rw [decide_eq_decide, hh_eq, hm_tau]; change _ ↔ (domL₁ hx).1 < x.m - tauLen hx; omega

private lemma tau₂_invTau₂ {y : KElem d n u₀ uₙ α} (hy : y.InImage) :
    tau₂ (invTau₂_inDomain hy) = y := by
  let hx := invTau₂_inDomain hy
  have hdom : (domL₂ hx).1 = (imgH hy).1 + invP hy := (invGen_domL_eq hy _ _ hx).2.1
  have hm_inv : (invTau₂ hy).m = y.m + invP hy := rfl
  refine tauGen_invGen hy _ hx _ ?_
  rw [decide_eq_decide, hdom, hm_inv]; omega

private noncomputable def involutionI₁ (x : KElem d n u₀ uₙ α) : KElem d n u₀ uₙ α := by
  classical exact if hx : x.InDomain then tau₁ hx
    else invTau₁ (x.inDomain_iff_not_inImage.not_left.mp hx)
private noncomputable def involutionI₂ (x : KElem d n u₀ uₙ α) : KElem d n u₀ uₙ α := by
  classical exact if hx : x.InDomain then tau₂ hx
    else invTau₂ (x.inDomain_iff_not_inImage.not_left.mp hx)

private lemma involutionI₁_involutive (x : KElem d n u₀ uₙ α) :
    involutionI₁ (involutionI₁ x) = x := by
  classical by_cases hx : x.InDomain
  · dsimp only [involutionI₁]
    rw [dite_eq_left hx, dite_eq_right (KElem.not_inDomain_of_inImage (tau₁_inImage hx))]
    dsimp only [tau₁, invTau₁]; exact invGen_tauGen hx _ _ _ rfl
  · have hy := x.inDomain_iff_not_inImage.not_left.mp hx
    dsimp only [involutionI₁]
    rw [dite_eq_right hx, dite_eq_left (invTau₁_inDomain hy)]
    dsimp only [tau₁, invTau₁]; exact tauGen_invGen hy _ _ _ rfl

private lemma involutionI₂_involutive (x : KElem d n u₀ uₙ α) :
    involutionI₂ (involutionI₂ x) = x := by
  classical by_cases hx : x.InDomain
  · dsimp only [involutionI₂]
    rw [dite_eq_left hx, dite_eq_right (KElem.not_inDomain_of_inImage (tau₂_inImage hx))]
    exact invTau₂_tau₂ hx
  · have hy := x.inDomain_iff_not_inImage.not_left.mp hx
    dsimp only [involutionI₂]
    rw [dite_eq_right hx, dite_eq_left (invTau₂_inDomain hy)]
    exact tau₂_invTau₂ hy

private lemma involutionI₂_weight (x : KElem d n u₀ uₙ α) :
    (involutionI₂ x).weight = -x.weight := by
  classical by_cases hx : x.InDomain
  · dsimp only [involutionI₂]; rw [dite_eq_left hx]; exact tauGen_weight hx _ _
  · dsimp only [involutionI₂]; rw [dite_eq_right hx]
    have hy := x.inDomain_iff_not_inImage.not_left.mp hx
    have h : (tau₂ (invTau₂_inDomain hy)).weight = -(invTau₂ hy).weight :=
      tauGen_weight (invTau₂_inDomain hy) _ _
    rw [tau₂_invTau₂ hy] at h; rw [h, neg_neg]

private lemma involutionI₂_ne (x : KElem d n u₀ uₙ α) : involutionI₂ x ≠ x := by
  classical intro heq; by_cases hx : x.InDomain
  · have him : (involutionI₂ x).InImage := by
      dsimp only [involutionI₂]; rw [dite_eq_left hx]; exact tau₂_inImage hx
    exact KElem.not_inDomain_of_inImage (heq ▸ him) hx
  · have hdom : (involutionI₂ x).InDomain := by
      dsimp only [involutionI₂]; rw [dite_eq_right hx]; exact invTau₂_inDomain _
    exact hx (heq ▸ hdom)

private lemma KElem.m_pos_of_ne {x : KElem d n u₀ uₙ α} (hu : u₀ ≠ uₙ) : 0 < x.m := by
  by_contra h0; have hm0 : x.m = 0 := Nat.eq_zero_of_not_pos h0
  exact hu (x.hlam0.symm.trans ((Fin.ext (by simp [hm0]) : Fin.last x.m = 0) ▸ x.hlamLast))

private lemma tau₂_preserves_nu_zero (hu : u₀ ≠ uₙ) {x : KElem d n u₀ uₙ α} (hx : x.InDomain) :
    (tau₂ hx).nu ⟨0, KElem.m_pos_of_ne hu⟩ = x.nu ⟨0, KElem.m_pos_of_ne hu⟩ := by
  rcases domL_bounds hx with ⟨_, _, _, _⟩
  have hcond : segCond (decide ((domL₂ hx).1 < x.m)) 0 (domL₁ hx).1 := by
    by_cases hltm : (domL₂ hx).1 < x.m
    · simp [hltm]
    · simp only [hltm, decide_false]; refine Nat.pos_of_ne_zero fun h0 ↦ hu ?_
      exact x.hlam0.symm.trans ((Fin.ext h0 : domL₁ hx = 0) ▸ (domL_spec hx).1.2.1.trans
        ((Fin.ext (by dsimp; omega) : domL₂ hx = Fin.last x.m) ▸ x.hlamLast))
  exact congrArg x.nu (Fin.ext (by
    change (tauFinEquiv hx _ _ (Sum.inl ⟨0, _⟩)).1 = 0
    dsimp only [tauFinEquiv]; rw [segFinEquiv_inl, ite_eq_left hcond]))

private lemma sum_KElem_filter_eq_zero (P : KElem d n u₀ uₙ α → Prop) [DecidablePred P]
    (hP_tau : ∀ (x : KElem d n u₀ uₙ α) (hx : x.InDomain), P x → P (tau₂ hx))
    (hP_inv : ∀ (y : KElem d n u₀ uₙ α) (hy : y.InImage), P y → P (invTau₂ hy)) :
    ∑ x ∈ Finset.univ.filter P, x.weight = 0 := by
  classical
  refine Finset.sum_involution (fun x _ ↦ involutionI₂ x)
    (fun x _ ↦ by rw [involutionI₂_weight, add_neg_cancel]) (fun x _ _ ↦ involutionI₂_ne x)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      by_cases hdom : x.InDomain
      · dsimp only [involutionI₂]; rw [dite_eq_left hdom]
        exact hP_tau x hdom (Finset.mem_filter.mp hx).2
      · dsimp only [involutionI₂]; rw [dite_eq_right hdom]
        exact hP_inv x _ (Finset.mem_filter.mp hx).2⟩)
    (fun x _ ↦ involutionI₂_involutive x)

end KElemTheory

/-! ### 3. Sum Bridges and Theorem 1 (`generalizationCH_one`, `generalizationCH_two`) -/

private lemma sum_filter_eq_sum_subtype {α M : Type*} [Fintype α] [AddCommMonoid M]
    (p : α → Prop) [DecidablePred p] (f : α → M) :
    (∑ a ∈ Finset.univ.filter p, f a) = ∑ a : {a : α // p a}, f a.1 :=
  (Finset.sum_coe_sort (Finset.univ.filter p) f).symm.trans
    (Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ by simp) _ _ fun _ ↦ rfl)

private lemma sum_comp_levelLabeling_sub {d n k : ℕ} {α : Fin n → ℕ}
    (hk : k ≤ n) (hα : α ∈ compositions (n * (d - 1)) n)
    (P : LevelLabeling d n (n - k) → Prop) [DecidablePred P]
    (F : LevelLabeling d n (n - k) → LevelLabeling d n k → CoeffRing n) :
    (∑ α₁ ∈ compositions (k * (d - 1)) n, ∑ ρ ∈ levelLabelingsOfComp d α₁ k,
        ∑ ν ∈ (levelLabelingsOfComp d (α - α₁) (n - k)).filter P, F ν ρ) =
      ∑ ρ : LevelLabeling d n k, ∑ ν ∈ Finset.univ.filter
        (fun ν ↦ P ν ∧ ∀ r, levelCount ν r + levelCount ρ r = α r), F ν ρ := by
  classical
  have h1 : ∀ α₁, (∑ ρ ∈ levelLabelingsOfComp d α₁ k,
      ∑ ν ∈ (levelLabelingsOfComp d (α - α₁) (n - k)).filter P, F ν ρ) =
      ∑ ρ ∈ Finset.univ.filter (fun ρ : LevelLabeling d n k ↦ levelCount ρ = α₁),
        ∑ ν ∈ (levelLabelingsOfComp d (α - levelCount ρ) (n - k)).filter P, F ν ρ := fun α₁ ↦ by
    rw [show levelLabelingsOfComp d α₁ k = Finset.univ.filter (fun ρ ↦ levelCount ρ = α₁) from
      Finset.ext fun ρ ↦ by simp [mem_levelLabelingsOfComp_iff, funext_iff]]
    exact Finset.sum_congr rfl fun ρ hρ ↦ by rw [(Finset.mem_filter.mp hρ).2]
  simp_rw [h1]
  rw [Finset.sum_fiberwise_of_maps_to (g := fun ρ : LevelLabeling d n k ↦ levelCount ρ)
    (t := compositions (k * (d - 1)) n) (fun ρ _ ↦ mem_compositions_iff.mpr (sum_levelCount ρ))]
  refine Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext ν; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_levelLabelingsOfComp_iff,
    Pi.sub_apply]
  refine ⟨fun ⟨hν, hP⟩ ↦ ⟨hP, fun r ↦ ?_⟩,
    fun ⟨hP, h⟩ ↦ ⟨fun r ↦ by rw [← h r, Nat.add_sub_cancel], hP⟩⟩
  have hle := (le_of_mem_levelLabelingsOfComp_sub hα (mem_compositions_iff.mpr (sum_levelCount ρ))
    hk (mem_levelLabelingsOfComp_iff.mpr hν)).1
  rw [hν r, Nat.sub_add_cancel (hle r)]

private lemma sum_generalizationCH_eq_sum_KElem {d n : ℕ} {u₀ uₙ : Fin n} {α : Fin n → ℕ}
    (hα : α ∈ compositions (n * (d - 1)) n)
    (P : ∀ k : ℕ, LevelLabeling d n (n - k) → Prop) [∀ k, DecidablePred (P k)] :
    (∑ k ∈ Finset.range (n + 1), ∑ α₁ ∈ compositions (k * (d - 1)) n,
      ∑ ν ∈ (levelLabelingsOfComp d (α - α₁) (n - k)).filter (P k),
        fernWeight d u₀ uₙ ν * jacCoeff d k α₁) =
    ∑ x ∈ Finset.univ.filter (fun x : KElem d n u₀ uₙ α ↦
      P x.S.card (fun i ↦ x.nu (i.cast (by have := x.hm; omega)))), x.weight := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : KElem d n u₀ uₙ α ↦ x.S.card)
    (t := Finset.range (n + 1)) (fun x _ ↦ Finset.mem_range.mpr (by have := x.hm; omega))]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  let sLam := Finset.univ.filter fun lam : Fin (n - k + 1) → Fin n ↦
    lam 0 = u₀ ∧ lam (Fin.last (n - k)) = uₙ
  let T (ν : LevelLabeling d n (n - k)) (S : {S : Finset (Fin n) // S.card = k})
      (lam : Fin (n - k + 1) → Fin n) (σ : Equiv.Perm S.1) (ρ : LevelLabeling d n k) :
      CoeffRing n := fernTerm d lam ν * permLabelWeight d S.1 S.2 σ ρ
  have hexp : (∑ α₁ ∈ compositions (k * (d - 1)) n,
      ∑ ν ∈ (levelLabelingsOfComp d (α - α₁) (n - k)).filter (P k),
        fernWeight d u₀ uₙ ν * jacCoeff d k α₁) =
      ∑ S : {S : Finset (Fin n) // S.card = k}, ∑ lam ∈ sLam, ∑ σ : Equiv.Perm S.1,
        ∑ ρ : LevelLabeling d n k, ∑ ν ∈ Finset.univ.filter (fun ν ↦
          P k ν ∧ ∀ r, levelCount ν r + levelCount ρ r = α r), T ν S lam σ ρ := by
    trans ∑ α₁ ∈ compositions (k * (d - 1)) n,
        ∑ ν ∈ (levelLabelingsOfComp d (α - α₁) (n - k)).filter (P k), ∑ lam ∈ sLam,
          ∑ S : {S : Finset (Fin n) // S.card = k}, ∑ σ : Equiv.Perm S.1,
            ∑ ρ ∈ levelLabelingsOfComp d α₁ k, T ν S lam σ ρ
    · simp_rw [fernWeight_def, jacCoeff_def, Finset.sum_mul, Finset.mul_sum]; rfl
    have hswap : ∀ α₁ : Fin n → ℕ,
        (∑ ν ∈ (levelLabelingsOfComp d (α - α₁) (n - k)).filter (P k), ∑ lam ∈ sLam,
          ∑ S : {S : Finset (Fin n) // S.card = k}, ∑ σ : Equiv.Perm S.1,
            ∑ ρ ∈ levelLabelingsOfComp d α₁ k, T ν S lam σ ρ) =
        ∑ S : {S : Finset (Fin n) // S.card = k}, ∑ lam ∈ sLam, ∑ σ : Equiv.Perm S.1,
          ∑ ν ∈ (levelLabelingsOfComp d (α - α₁) (n - k)).filter (P k),
            ∑ ρ ∈ levelLabelingsOfComp d α₁ k, T ν S lam σ ρ := fun α₁ ↦ by
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    simp_rw [hswap]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun S _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
    exact sum_comp_levelLabeling_sub hk_le hα (P k) (fun ν ρ ↦ T ν S lam σ ρ)
  rw [hexp]; dsimp only [sLam]; simp_rw [sum_filter_eq_sum_subtype]
  simp_rw [fun S lam σ ↦ (Fintype.sum_sigma' (fun ρ (ν : {ν : LevelLabeling d n (n - k) //
    P k ν ∧ ∀ r, levelCount ν r + levelCount ρ r = α r}) ↦ T ν.1 S lam σ ρ)).symm]
  rw [Finset.sum_congr rfl fun S _ ↦ Finset.sum_comm]; simp_rw [← Fintype.sum_prod_type']
  rw [← Fintype.sum_sigma', Finset.filter_filter, sum_filter_eq_sum_subtype]
  have hcastP : ∀ {a b : ℕ} (hab : a = b) (ν : LevelLabeling d n (n - a)),
      P a ν → P b (fun i ↦ ν (i.cast (congrArg (n - ·) hab.symm))) := by
    rintro a b rfl _ h; exact h
  let e : (Σ S : {S : Finset (Fin n) // S.card = k}, Equiv.Perm S.1 ×
      {lam : Fin (n - k + 1) → Fin n // lam 0 = u₀ ∧ lam (Fin.last (n - k)) = uₙ} ×
      (Σ ρ : LevelLabeling d n k,
        {ν : LevelLabeling d n (n - k) // P k ν ∧ ∀ r, levelCount ν r + levelCount ρ r = α r})) ≃
      {x : KElem d n u₀ uₙ α //
        P x.S.card (fun i ↦ x.nu (i.cast (by have := x.hm; omega))) ∧ x.S.card = k} :=
    { toFun := fun ⟨S, σ, lam, ρ, ν⟩ ↦
        ⟨⟨n - k, S.1, by have := S.2; omega, lam.1, lam.2.1, lam.2.2, ν.1, σ,
          fun i ↦ ρ (i.cast S.2), fun r ↦ by rw [levelCount_cast]; exact ν.2.2 r⟩,
          hcastP S.2.symm ν.1 ν.2.1, S.2⟩
      invFun := fun ⟨x, hP, hSk⟩ ↦
        ⟨⟨x.S, hSk⟩, x.sigma,
          ⟨fun i ↦ x.lam (i.cast (by have := x.hm; have := hSk; omega)), x.hlam0,
            (congrArg x.lam (Fin.ext (by simp))).trans x.hlamLast⟩,
          fun i ↦ x.rho (i.cast hSk.symm),
          ⟨fun i ↦ x.nu (i.cast (by have := x.hm; have := hSk; omega)),
            hcastP hSk (fun i ↦ x.nu (i.cast (by have := x.hm; omega))) hP,
            fun r ↦ by rw [levelCount_cast, levelCount_cast]; exact x.hcount r⟩⟩
      left_inv := fun ⟨⟨S, hS⟩, _, ⟨_, _⟩, _, ⟨_, _⟩⟩ ↦ by subst hS; rfl
      right_inv := fun ⟨x, _, _⟩ ↦ Subtype.ext (KElem.ext (by dsimp; have := x.hm; omega) rfl
        (fun _ ↦ congrArg x.lam (Fin.ext rfl)) (fun _ ↦ congrArg x.nu (Fin.ext rfl))
        (fun _ ↦ rfl) (fun _ ↦ congrArg x.rho (Fin.ext rfl))) }
  exact Fintype.sum_equiv e _ _ fun ⟨⟨S, hS⟩, _, _, _, _⟩ ↦ by subst hS; rfl

/-- **First Generalized Cayley--Hamilton Identity** (`arXiv:2111.10739v1`, Theorem 1,
Eq. `(4)`, with the intended `n - k` index): for `d, n : ℕ`, `u₀ uₙ : Fin n`, and
`α ∈ compositions (n * (d - 1)) n`, the alternating fern--Jacobian sum vanishes. -/
theorem generalizationCH_one {d n : ℕ} (u₀ uₙ : Fin n)
    {α : Fin n → ℕ} (hα : α ∈ compositions (n * (d - 1)) n) :
    ∑ k ∈ Finset.range (n + 1), ∑ α₁ ∈ compositions (k * (d - 1)) n,
      ∑ ν ∈ levelLabelingsOfComp d (α - α₁) (n - k),
        fernWeight d u₀ uₙ ν * jacCoeff d k α₁ = 0 := by
  classical
  have hsum := sum_generalizationCH_eq_sum_KElem (d := d) (n := n) (u₀ := u₀) (uₙ := uₙ)
    hα (fun _ _ ↦ True)
  simp only [Finset.filter_true] at hsum; rw [hsum]
  simpa using sum_KElem_filter_eq_zero (fun _ : KElem d n u₀ uₙ α ↦ True)
    (fun _ _ h ↦ h) (fun _ _ h ↦ h)

/-- **Second Generalized Cayley--Hamilton Identity** (`arXiv:2111.10739v1`, Theorem 1,
Eq. `(5)`): for `d, n : ℕ`, `β : Fin (d - 1) → Fin n`, distinct `u₀ ≠ uₙ : Fin n` (which forces
`2 ≤ n`), and `α ∈ compositions (n * (d - 1)) n`, restricting the level-`0` tuple to `β` still
yields `0`. -/
theorem generalizationCH_two {d n : ℕ}
    (β : Fin (d - 1) → Fin n) {u₀ uₙ : Fin n} (hu : u₀ ≠ uₙ)
    {α : Fin n → ℕ} (hα : α ∈ compositions (n * (d - 1)) n) :
    ∑ k ∈ Finset.range n, ∑ α₁ ∈ compositions (k * (d - 1)) n,
      ∑ ν ∈ (levelLabelingsOfComp d (α - α₁) (n - k)).filter
          (fun ν ↦ if h : 0 < n - k then ν ⟨0, h⟩ = β else False),
        fernWeight d u₀ uₙ ν * jacCoeff d k α₁ = 0 := by
  classical
  let P : ∀ k : ℕ, LevelLabeling d n (n - k) → Prop :=
    fun k ν ↦ if h : 0 < n - k then ν ⟨0, h⟩ = β else False
  have hrange : (∑ k ∈ Finset.range n, ∑ α₁ ∈ compositions (k * (d - 1)) n,
      ∑ ν ∈ (levelLabelingsOfComp d (α - α₁) (n - k)).filter (P k),
        fernWeight d u₀ uₙ ν * jacCoeff d k α₁) =
      ∑ k ∈ Finset.range (n + 1), ∑ α₁ ∈ compositions (k * (d - 1)) n,
        ∑ ν ∈ (levelLabelingsOfComp d (α - α₁) (n - k)).filter (P k),
          fernWeight d u₀ uₙ ν * jacCoeff d k α₁ := by
    symm; rw [Finset.sum_range_succ, add_eq_left]
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun ν hν ↦ by simp [P] at hν
  rw [hrange, sum_generalizationCH_eq_sum_KElem hα P]
  have hfilt : (Finset.univ.filter fun x : KElem d n u₀ uₙ α ↦
      P x.S.card (fun i ↦ x.nu (i.cast (by have := x.hm; omega)))) =
      Finset.univ.filter fun x : KElem d n u₀ uₙ α ↦ x.nu ⟨0, KElem.m_pos_of_ne hu⟩ = β := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
    have hsub : 0 < n - x.S.card := by
      have := x.hm; have := KElem.m_pos_of_ne hu (x := x); omega
    rw [dite_eq_left hsub]; rfl
  rw [hfilt]; refine sum_KElem_filter_eq_zero _ (fun x hx hnu ↦ ?_) (fun y hy hnu' ↦ ?_)
  · rw [tau₂_preserves_nu_zero hu hx, hnu]
  · have hcongr := congrArg (fun z : KElem d n u₀ uₙ α ↦ z.nu ⟨0, KElem.m_pos_of_ne hu⟩)
      (tau₂_invTau₂ hy)
    rw [tau₂_preserves_nu_zero hu (invTau₂_inDomain hy)] at hcongr; exact hcongr.trans hnu'

end GenCayleyHamilton

end Papers.arxiv_2111_10739
