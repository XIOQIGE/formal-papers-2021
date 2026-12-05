module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Leroux, "State Complexity of
   Protocols With Leaders", arXiv:2109.15171, https://arxiv.org/abs/2109.15171. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_15171.Stabilization
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bottom Configurations and Iterative Extraction

This module formalizes Section 6 (`sec:bot`, `main.tex:288-373`) of Jérôme Leroux, *"State
Complexity of Protocols With Leaders"* (`arXiv:2109.15171`).

## Main definitions

* `extractStepBound`: the single-step bound `(1 + d · (1 + s · ‖T‖_∞ + ‖ρ‖_∞)^{d^d}) · s` from
  Lemma `lem:extract`.
* `extractBound`: the doubly-exponential bound
  `(4 + 4 · ‖T‖_∞ + 2 · ‖ρ‖_∞)^{d^d · (1 + (2 + d^d)^{d+1})}` from Theorem `thm:extract`.

## Main results

* `extract_step` (`lem:extract`, `main.tex:308-340`): given a `T|_Q`-bottom configuration `ρ|_Q`
  with component size `s` and `d = |P \ Q|`, one can reach via a short word `σ` either a
  configuration agreeing on `Q` and strictly larger on `P \ Q`, or a strictly larger subset
  `Q' ⊃ Q` with a `T|_{Q'}`-bottom configuration of small component size.
* `extract_bottom_config` (`thm:extract`, `main.tex:294-304, 343-373`): from any configuration `ρ`,
  there exist short words `σ, w ∈ T*`, a subset `Q ⊆ P`, and configurations `α, β` with
  `ρ →^σ α →^w β`, `α|_Q = β|_Q`, `α(p) < β(p)` on `P \ Q`, `α|_Q` being `T|_Q`-bottom, and
  all sizes/lengths/component cardinality bounded by `extractBound`.
-/

public section

namespace Papers.arxiv_2109_15171

universe u

/-- Single-step bound `(1 + d · (1 + s · tNorm + rNorm)^{d^d}) · s` in Lemma `lem:extract`. -/
def extractStepBound (d s tNorm rNorm : ℕ) : ℕ :=
  (1 + d * (1 + s * tNorm + rNorm) ^ (d ^ d)) * s

/-- Characterization of `extractStepBound`. -/
theorem extractStepBound_eq (d s tNorm rNorm : ℕ) :
    extractStepBound d s tNorm rNorm = (1 + d * (1 + s * tNorm + rNorm) ^ (d ^ d)) * s := by
  rfl

/-- Doubly-exponential bound `(4 + 4 · tNorm + 2 · rNorm)^{d^d · (1 + (2 + d^d)^{d+1})}`
in Theorem `thm:extract`. -/
def extractBound (d tNorm rNorm : ℕ) : ℕ :=
  (4 + 4 * tNorm + 2 * rNorm) ^ (d ^ d * (1 + (2 + d ^ d) ^ (d + 1)))

/-- Characterization of `extractBound`. -/
theorem extractBound_eq (d tNorm rNorm : ℕ) :
    extractBound d tNorm rNorm =
      (4 + 4 * tNorm + 2 * rNorm) ^ (d ^ d * (1 + (2 + d ^ d) ^ (d + 1))) := by
  rfl

/-! ### Helper Lemmas on Finite Reachable Sets and Sequences -/

/-- Every `ReachWord` inside a Petri net `T` starting from `α` stays inside the reachable set
`{γ | T.Reachable α γ}`. -/
private theorem reachWord_to_reachWordIn_reachable {P : Type u} {T : PetriNet P}
    {σ : List (Transition P)} {α₀ α β : P → ℕ}
    (hσ : ∀ t ∈ σ, t ∈ T.transitions) (h0 : T.Reachable α₀ α) (h : ReachWord σ α β) :
    ReachWordIn {γ | T.Reachable α₀ γ} σ α β := by
  induction σ generalizing α with
  | nil =>
    rw [reachWord_nil_iff] at h
    subst h
    exact ReachWordIn.nil h0
  | cons t σ ih =>
    rw [reachWord_cons_iff] at h
    rcases h with ⟨γ, hstep, hrest⟩
    have ht : t ∈ T.transitions := hσ t (List.mem_cons_self ..)
    have h0γ : T.Reachable α₀ γ :=
      T.reachable_trans h0 (PetriNet.reachable_iff.mpr ⟨[t], by simp [ht], ReachWord.single hstep⟩)
    exact ReachWordIn.cons h0 hstep
      (ih (fun t' ht' ↦ hσ t' (List.mem_cons_of_mem _ ht')) h0γ hrest)

/-- The final configuration of a `ReachWordIn X` run belongs to `X`. -/
private theorem ReachWordIn.end_mem {P : Type u} {X : Set (P → ℕ)}
    {σ : List (Transition P)} {α β : P → ℕ} (h : ReachWordIn X σ α β) : β ∈ X := by
  induction h with
  | nil hα => exact hα
  | cons _ _ _ ih => exact ih

/-- In a `T`-bottom configuration `ρ`, every configuration reachable from `ρ` lies in
`T.component ρ`, so any return path from `γ` to `ρ` shortens to length `< |T.component ρ|`. -/
private theorem exists_short_return_of_isBottom {P : Type u} {T : PetriNet P} {ρ γ : P → ℕ}
    (hbot : T.IsBottom ρ) (hργ : T.Reachable ρ γ) :
    ∃ w : List (Transition P), (∀ t ∈ w, t ∈ T.transitions) ∧
      w.length < (T.component ρ).ncard ∧ ReachWord w γ ρ := by
  rcases PetriNet.isBottom_iff.mp hbot with ⟨hfin, hret⟩
  rcases PetriNet.reachable_iff.mp (hret γ hργ) with ⟨w, hwmem, hwreach⟩
  have hsub : ∀ {τ : List (Transition P)} {a b : P → ℕ},
      (∀ t ∈ τ, t ∈ T.transitions) → T.Reachable ρ a → T.Reachable b ρ → ReachWord τ a b →
      ReachWordIn (T.component ρ) τ a b := by
    intro τ
    induction τ with
    | nil =>
      intro a b _ hρa hbρ hrun
      rw [reachWord_nil_iff] at hrun
      subst hrun
      exact ReachWordIn.nil (PetriNet.mem_component_iff.mpr ⟨hρa, hbρ⟩)
    | cons t τ ih =>
      intro a b hτ hρa hbρ hrun
      rw [reachWord_cons_iff] at hrun
      rcases hrun with ⟨m, hstep, hrest⟩
      have ht : t ∈ T.transitions := hτ t (List.mem_cons_self ..)
      have hρm : T.Reachable ρ m :=
        T.reachable_trans hρa
          (PetriNet.reachable_iff.mpr ⟨[t], by simp [ht], ReachWord.single hstep⟩)
      have haρ : T.Reachable a ρ := hret a hρa
      exact ReachWordIn.cons (PetriNet.mem_component_iff.mpr ⟨hρa, haρ⟩) hstep
        (ih (fun t' ht' ↦ hτ t' (List.mem_cons_of_mem _ ht')) hρm hbρ hrest)
  have hin := hsub hwmem hργ (T.reachable_refl ρ) hwreach
  rcases hin.exists_short hfin with ⟨w', hw'len, hw'sub, hw'in⟩
  exact ⟨w', fun t ht ↦ hwmem t (hw'sub t ht), hw'len, hw'in.toReachWord⟩

/-- If the set `X` of configurations `T`-reachable from `α` is finite, then `X` contains a
`T`-bottom configuration `β` reachable from `α` in fewer than `|X|` steps, with
`|T.component β| ≤ |X|`. -/
private theorem exists_bottom_in_finite_reachable {P : Type u} {T : PetriNet P} {α : P → ℕ}
    (hX : {γ | T.Reachable α γ}.Finite) :
    ∃ (β : P → ℕ) (w : List (Transition P)),
      (∀ t ∈ w, t ∈ T.transitions) ∧
      w.length < {γ | T.Reachable α γ}.ncard ∧
      ReachWord w α β ∧
      T.IsBottom β ∧
      (T.component β).ncard ≤ {γ | T.Reachable α γ}.ncard := by
  classical
  let X : Set (P → ℕ) := {γ | T.Reachable α γ}
  have hαX : α ∈ hX.toFinset := hX.mem_toFinset.mpr (T.reachable_refl α)
  let R : (P → ℕ) → Set (P → ℕ) := fun γ ↦ {δ | T.Reachable γ δ}
  rcases Finset.exists_min_image hX.toFinset (fun γ ↦ (R γ).ncard) ⟨α, hαX⟩ with
    ⟨β, hβmem, hβmin⟩
  have hαβ : T.Reachable α β := hX.mem_toFinset.mp hβmem
  have hRβ_sub : R β ⊆ X := fun δ hδ ↦ T.reachable_trans hαβ hδ
  have hRβ_fin : (R β).Finite := hX.subset hRβ_sub
  have hret : ∀ δ : P → ℕ, T.Reachable β δ → T.Reachable δ β := by
    intro δ hβδ
    have hδX : δ ∈ hX.toFinset := hX.mem_toFinset.mpr (T.reachable_trans hαβ hβδ)
    have hsub : R δ ⊆ R β := fun η hη ↦ T.reachable_trans hβδ hη
    have hle : (R β).ncard ≤ (R δ).ncard := hβmin δ hδX
    have heq : R δ = R β := Set.eq_of_subset_of_ncard_le hsub hle hRβ_fin
    have hβR : β ∈ R β := T.reachable_refl β
    rw [← heq] at hβR
    exact hβR
  have hcomp_sub : T.component β ⊆ X := fun δ hδ ↦
    T.reachable_trans hαβ (PetriNet.mem_component_iff.mp hδ).1
  have hbot : T.IsBottom β := PetriNet.isBottom_iff.mpr ⟨hX.subset hcomp_sub, hret⟩
  have hcomp_card : (T.component β).ncard ≤ X.ncard := Set.ncard_le_ncard hcomp_sub hX
  rcases PetriNet.reachable_iff.mp hαβ with ⟨w₀, hw₀mem, hw₀reach⟩
  have hin : ReachWordIn X w₀ α β :=
    reachWord_to_reachWordIn_reachable hw₀mem (T.reachable_refl α) hw₀reach
  rcases hin.exists_short hX with ⟨w, hwlen, hwsub, hwin⟩
  exact ⟨β, w, fun t ht ↦ hw₀mem t (hwsub t ht), hwlen, hwin.toReachWord, hbot, hcomp_card⟩

/-- Reverse-indexed threshold sequence for Lemma `lem:extract`:
`extractSeq s tNorm rNorm r` corresponds to `λ_{d - r}` in `main.tex:319`. -/
private def extractSeq (s tNorm rNorm : ℕ) : ℕ → ℕ
  | 0 => 1 + s * tNorm + rNorm
  | r + 1 => s * (extractSeq s tNorm rNorm r) ^ (r + 1) * tNorm + extractSeq s tNorm rNorm r

private theorem extractSeq_pos (s tNorm rNorm r : ℕ) : 1 ≤ extractSeq s tNorm rNorm r := by
  induction r with
  | zero => dsimp [extractSeq]; omega
  | succ r ih => dsimp [extractSeq]; omega

private theorem extractSeq_mono (s tNorm rNorm : ℕ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    extractSeq s tNorm rNorm r₁ ≤ extractSeq s tNorm rNorm r₂ := by
  induction h with
  | refl => exact le_refl _
  | step _ ih =>
    dsimp [extractSeq]
    exact le_trans ih (Nat.le_add_left _ _)

private theorem extractSeq_succ_le (s tNorm rNorm r : ℕ) :
    extractSeq s tNorm rNorm (r + 1) ≤
      extractSeq s tNorm rNorm 0 * (extractSeq s tNorm rNorm r) ^ (r + 1) := by
  have hpos : 1 ≤ extractSeq s tNorm rNorm r := extractSeq_pos s tNorm rNorm r
  have hle_pow : extractSeq s tNorm rNorm r ≤ (extractSeq s tNorm rNorm r) ^ (r + 1) :=
    le_self_pow₀ hpos (Nat.succ_ne_zero r)
  have h0 : 1 + s * tNorm ≤ extractSeq s tNorm rNorm 0 := by
    dsimp [extractSeq]; omega
  calc
    extractSeq s tNorm rNorm (r + 1)
        = s * tNorm * (extractSeq s tNorm rNorm r) ^ (r + 1) + extractSeq s tNorm rNorm r := by
          dsimp [extractSeq]; ring
    _ ≤ s * tNorm * (extractSeq s tNorm rNorm r) ^ (r + 1) +
        (extractSeq s tNorm rNorm r) ^ (r + 1) := Nat.add_le_add_left hle_pow _
    _ = (1 + s * tNorm) * (extractSeq s tNorm rNorm r) ^ (r + 1) := by ring
    _ ≤ extractSeq s tNorm rNorm 0 * (extractSeq s tNorm rNorm r) ^ (r + 1) :=
      Nat.mul_le_mul_right _ h0

/-- Exponent bound `extractSeq ... (d - 1) ^ d ≤ (extractSeq ... 0) ^ (d ^ d)` (`main.tex:319`). -/
private theorem extractSeq_pow_le (s tNorm rNorm : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (extractSeq s tNorm rNorm (d - 1)) ^ d ≤ (extractSeq s tNorm rNorm 0) ^ (d ^ d) := by
  have hstep : ∀ r : ℕ, r < d →
      extractSeq s tNorm rNorm r ≤ (extractSeq s tNorm rNorm 0) ^ (d ^ r) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp
    | succ r ih =>
      intro hr
      have ihr := ih (by omega)
      have hpow1 : 1 ≤ d ^ r := Nat.one_le_pow _ _ (by omega)
      have hexp : 1 + (r + 1) * d ^ r ≤ d ^ (r + 1) := by
        have hrm : r + 1 ≤ d - 1 := by omega
        calc
          1 + (r + 1) * d ^ r ≤ d ^ r + (d - 1) * d ^ r :=
            Nat.add_le_add hpow1 (Nat.mul_le_mul_right _ hrm)
          _ = (1 + (d - 1)) * d ^ r := by ring
          _ = d * d ^ r := by rw [Nat.add_sub_cancel' hd]
          _ = d ^ (r + 1) := (pow_succ' d r).symm
      calc
        extractSeq s tNorm rNorm (r + 1)
            ≤ extractSeq s tNorm rNorm 0 * (extractSeq s tNorm rNorm r) ^ (r + 1) :=
          extractSeq_succ_le s tNorm rNorm r
        _ ≤ extractSeq s tNorm rNorm 0 * ((extractSeq s tNorm rNorm 0) ^ (d ^ r)) ^ (r + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ihr _)
        _ = extractSeq s tNorm rNorm 0 * (extractSeq s tNorm rNorm 0) ^ ((r + 1) * d ^ r) := by
          rw [← pow_mul, mul_comm (d ^ r) (r + 1)]
        _ = (extractSeq s tNorm rNorm 0) ^ (1 + (r + 1) * d ^ r) := by
          rw [← pow_succ', add_comm]
        _ ≤ (extractSeq s tNorm rNorm 0) ^ (d ^ (r + 1)) :=
          Nat.pow_le_pow_right (extractSeq_pos s tNorm rNorm 0) hexp
  have h1 := hstep (d - 1) (by omega)
  calc
    (extractSeq s tNorm rNorm (d - 1)) ^ d
        ≤ ((extractSeq s tNorm rNorm 0) ^ (d ^ (d - 1))) ^ d := Nat.pow_le_pow_left h1 d
    _ = (extractSeq s tNorm rNorm 0) ^ (d * d ^ (d - 1)) := by rw [← pow_mul, mul_comm]
    _ = (extractSeq s tNorm rNorm 0) ^ (d ^ d) := by
      rw [← pow_succ', Nat.sub_add_cancel hd]

/-- Cardinality of the product set `{γ : Q' → ℕ | γ|_Q ∈ C ∧ ∀ p ∈ R, γ p < L}` when `Q' = Q ∪ R`
with `Q` and `R` disjoint. -/
private theorem ncard_restricted_box {P : Type u} [Finite P] {Q R : Set P}
    (hdisj : Disjoint Q R) {C : Set (Q → ℕ)} (hC : C.Finite) (L : ℕ) :
    let Q' : Set P := Q ∪ R
    let M : Set (Q' → ℕ) :=
      {γ | (fun q : Q ↦ γ ⟨q.1, Or.inl q.2⟩) ∈ C ∧ ∀ p : P, (hp : p ∈ R) → γ ⟨p, Or.inr hp⟩ < L}
    M.Finite ∧ M.ncard = C.ncard * L ^ R.ncard := by
  classical
  have _ : Fintype P := Fintype.ofFinite P
  intro Q' M
  let S : Set ((Q → ℕ) × (R → Fin L)) := C ×ˢ (Set.univ : Set (R → Fin L))
  have hS_fin : S.Finite := hC.prod (Set.toFinite _)
  let combine : (Q → ℕ) × (R → Fin L) → (Q' → ℕ) := fun pair q' ↦
    if hq : q'.1 ∈ Q then pair.1 ⟨q'.1, hq⟩
    else (pair.2 ⟨q'.1, q'.2.resolve_left hq⟩).1
  have himg : combine '' S = M := by
    ext γ
    constructor
    · rintro ⟨⟨c, f⟩, ⟨hcC, _⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · have heq : (fun q : Q ↦ combine (c, f) ⟨q.1, Or.inl q.2⟩) = c := by
          funext q
          simp [combine, q.2]
        rwa [heq]
      · intro p hpR
        have hpQ : p ∉ Q := Set.disjoint_right.mp hdisj hpR
        simp [combine, hpQ]
    · rintro ⟨hγC, hγR⟩
      refine ⟨(fun q : Q ↦ γ ⟨q.1, Or.inl q.2⟩,
        fun r : R ↦ ⟨γ ⟨r.1, Or.inr r.2⟩, hγR r.1 r.2⟩), ⟨hγC, Set.mem_univ _⟩, ?_⟩
      funext q'
      by_cases hq : q'.1 ∈ Q
      · simp [combine, hq]
      · simp [combine, hq]
  have hinj : Set.InjOn combine S := by
    intro ⟨c₁, f₁⟩ _ ⟨c₂, f₂⟩ _ heq
    apply Prod.ext
    · funext q
      have := congr_fun heq ⟨q.1, Or.inl q.2⟩
      simpa [combine, q.2] using this
    · funext r
      have hrQ : r.1 ∉ Q := Set.disjoint_right.mp hdisj r.2
      have := congr_fun heq ⟨r.1, Or.inr r.2⟩
      simp only [combine, hrQ, dite_false] at this
      exact Fin.ext this
  have hMfin : M.Finite := himg ▸ hS_fin.image combine
  refine ⟨hMfin, ?_⟩
  have hcardM : M.ncard = S.ncard := by
    rw [Set.ncard_eq_toFinset_card _ hMfin, Set.ncard_eq_toFinset_card _ hS_fin]
    have htoF : hMfin.toFinset = hS_fin.toFinset.image combine := by
      ext γ
      simp only [Set.Finite.mem_toFinset, Finset.mem_image]
      rw [← himg]
      rfl
    rw [htoF]
    exact Finset.card_image_of_injOn (fun x hx y hy hxy ↦
      hinj (hS_fin.mem_toFinset.mp hx) (hS_fin.mem_toFinset.mp hy) hxy)
  rw [hcardM, Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin]
  have hcardR : Fintype.card R = R.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rw [hcardR]

/-- Restricting a `T|_{Q'}`-firing sequence to a subset `Q ⊆ Q'`. -/
private theorem reachWord_restrict_subset {P : Type u} {Q Q' : Set P} (hsub : Q ⊆ Q')
    {τ : List (Transition P)} {α β : Q' → ℕ}
    (h : ReachWord (τ.map (Transition.restrict Q')) α β) :
    ReachWord (τ.map (Transition.restrict Q))
      (fun q : Q ↦ α ⟨q.1, hsub q.2⟩) (fun q : Q ↦ β ⟨q.1, hsub q.2⟩) := by
  induction τ generalizing α with
  | nil =>
    rw [List.map_nil, reachWord_nil_iff] at h ⊢
    funext q; exact congr_fun h _
  | cons t τ ih =>
    rw [List.map_cons, reachWord_cons_iff] at h ⊢
    rcases h with ⟨μ, hstep, hrest⟩
    rcases step_iff.mp hstep with ⟨δ, hα, hμ⟩
    refine ⟨fun q ↦ μ ⟨q.1, hsub q.2⟩,
      step_iff.mpr ⟨fun q ↦ δ ⟨q.1, hsub q.2⟩, ?_, ?_⟩, ih hrest⟩
    · funext q
      have := congr_fun hα ⟨q.1, hsub q.2⟩
      simpa [Transition.restrict_src, restrictConfig_apply] using this
    · funext q
      have := congr_fun hμ ⟨q.1, hsub q.2⟩
      simpa [Transition.restrict_tgt, restrictConfig_apply] using this

/-! ### Lemma `lem:extract` (`main.tex:308-340`) -/

/-- Lemma `lem:extract` (`main.tex:308-340`): given a `T|_Q`-bottom configuration `ρ|_Q`,
one can reach in at most `extractStepBound d s ‖T‖_∞ ‖ρ‖_∞` steps either a configuration `ρ'`
with `ρ'|_Q = ρ|_Q` and `ρ'(p) > ρ(p)` on `P \ Q`, or a strict superset `Q' ⊃ Q` where `ρ'|_{Q'}`
is `T|_{Q'}`-bottom with component cardinality at most `extractStepBound d s ‖T‖_∞ ‖ρ‖_∞`. -/
theorem extract_step {P : Type u} [Fintype P] (T : PetriNet P) (ρ : P → ℕ) (Q : Set P)
    (hbot : (T.restrict Q).IsBottom (restrictConfig Q ρ)) :
    ∃ (σ : List (Transition P)) (ρ' : P → ℕ),
      (∀ t ∈ σ, t ∈ T.transitions) ∧
      σ.length ≤ extractStepBound (Qᶜ : Set P).ncard
        ((T.restrict Q).component (restrictConfig Q ρ)).ncard T.infNorm (configInfNorm ρ) ∧
      ReachWord σ ρ ρ' ∧
      ((restrictConfig Q ρ' = restrictConfig Q ρ ∧ ∀ p : P, p ∉ Q → ρ p < ρ' p) ∨
       (∃ Q' : Set P, Q ⊂ Q' ∧
         (T.restrict Q').IsBottom (restrictConfig Q' ρ') ∧
         ((T.restrict Q').component (restrictConfig Q' ρ')).ncard ≤
           extractStepBound (Qᶜ : Set P).ncard
             ((T.restrict Q).component (restrictConfig Q ρ)).ncard
             T.infNorm (configInfNorm ρ))) := by
  classical
  set s := ((T.restrict Q).component (restrictConfig Q ρ)).ncard
  set d := (Qᶜ : Set P).ncard
  have hs_pos : 1 ≤ s := by
    have hfin := (PetriNet.isBottom_iff.mp hbot).1
    have hne : ((T.restrict Q).component (restrictConfig Q ρ)).Nonempty :=
      ⟨restrictConfig Q ρ, (T.restrict Q).mem_component_self _⟩
    exact Set.ncard_pos hfin |>.mpr hne
  by_cases hd0 : d = 0
  · -- Degenerate case `Q = Set.univ` (`P \ Q = ∅`).
    have hQuniv : ∀ p : P, p ∈ Q := by
      intro p
      by_contra hp
      have hne : (Qᶜ : Set P).Nonempty := ⟨p, hp⟩
      have hpos := (Set.ncard_pos (Set.toFinite _)).mpr hne
      omega
    refine ⟨[], ρ, by simp, Nat.zero_le _, ReachWord.refl ρ,
      Or.inl ⟨rfl, fun p hp ↦ (hp (hQuniv p)).elim⟩⟩
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
  let Λ : ℕ → ℕ := extractSeq s T.infNorm (configInfNorm ρ)
  have hΛpow : (Λ (d - 1)) ^ d ≤ (Λ 0) ^ (d ^ d) :=
    extractSeq_pow_le s T.infNorm (configInfNorm ρ) hd_pos
  have hbound_ge :
      (1 + d * (Λ (d - 1)) ^ d) * s ≤ extractStepBound d s T.infNorm (configInfNorm ρ) := by
    rw [extractStepBound_eq]
    exact Nat.mul_le_mul_right s (Nat.add_le_add_left (Nat.mul_le_mul_left d hΛpow) 1)
  -- Reverse induction on `rem = |Qᶜ \ A|`.
  suffices hrec : ∀ (rem : ℕ) (A : Set P) (τ : List (Transition P)) (ρn : P → ℕ),
      A ⊆ Qᶜ → (Qᶜ \ A).ncard = rem →
      (∀ t ∈ τ, t ∈ T.transitions) →
      ReachWord τ ρ ρn →
      τ.length ≤ A.ncard * (Λ (d - 1)) ^ d * s →
      (∀ p ∈ A, Λ rem ≤ ρn p) →
      ∃ (σ : List (Transition P)) (ρ' : P → ℕ),
        (∀ t ∈ σ, t ∈ T.transitions) ∧
        σ.length ≤ (1 + d * (Λ (d - 1)) ^ d) * s ∧
        ReachWord σ ρ ρ' ∧
        ((restrictConfig Q ρ' = restrictConfig Q ρ ∧ ∀ p : P, p ∉ Q → ρ p < ρ' p) ∨
         (∃ Q' : Set P, Q ⊂ Q' ∧
           (T.restrict Q').IsBottom (restrictConfig Q' ρ') ∧
           ((T.restrict Q').component (restrictConfig Q' ρ')).ncard ≤
             (1 + d * (Λ (d - 1)) ^ d) * s)) by
    have h0card : (Qᶜ \ (∅ : Set P)).ncard = d := by simp [d]
    rcases hrec d ∅ [] ρ (Set.empty_subset _) h0card (by simp) (ReachWord.refl ρ) (by simp)
      (fun _ h ↦ nomatch h) with ⟨σ, ρ', hσmem, hσlen, hreach, hdisj⟩
    refine ⟨σ, ρ', hσmem, le_trans hσlen hbound_ge, hreach, ?_⟩
    rcases hdisj with h1 | ⟨Q', hss, hbot', hcard'⟩
    · exact Or.inl h1
    · exact Or.inr ⟨Q', hss, hbot', le_trans hcard' hbound_ge⟩
  intro rem
  induction rem with
  | zero =>
    -- Case `n = d`: `A = Qᶜ`, so `ρn(p) ≥ Λ 0` for all `p ∉ Q`.
    intro A τ ρn hAsub hrem0 hτmem hτreach hτlen hAlarge
    have hAeq : A = Qᶜ := by
      have hdiff0 : Qᶜ \ A = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hrem0
      exact Set.Subset.antisymm hAsub (Set.sdiff_eq_empty.mp hdiff0)
    have hAcard : A.ncard = d := hAeq ▸ rfl
    have hρQ_reach : (T.restrict Q).Reachable (restrictConfig Q ρ) (restrictConfig Q ρn) :=
      T.reachable_restrict Q (PetriNet.reachable_iff.mpr ⟨τ, hτmem, hτreach⟩)
    rcases exists_short_return_of_isBottom hbot hρQ_reach with ⟨wQ, hwQmem, hwQlen, hwQreach⟩
    rcases exists_lift_word_restrict hwQmem with ⟨w, hwmem, hwmap, hwlen⟩
    have hlarge : ∀ p : P, p ∉ Q → w.length * T.infNorm ≤ ρn p := by
      intro p hp
      have hpA : p ∈ A := hAeq ▸ hp
      have h1 : Λ 0 ≤ ρn p := hAlarge p hpA
      have h2 : w.length ≤ s := by omega
      have h3 : w.length * T.infNorm ≤ s * T.infNorm := Nat.mul_le_mul_right _ h2
      dsimp [Λ, extractSeq] at h1
      omega
    rcases reachWord_lift_of_large hwmem (hwmap.symm ▸ hwQreach) hlarge with
      ⟨ρ', hwreach, hρ'Q, hρ'low⟩
    refine ⟨τ ++ w, ρ', ?_, ?_, hτreach.comp hwreach, Or.inl ⟨hρ'Q, ?_⟩⟩
    · intro t ht
      exact (List.mem_append.mp ht).elim (hτmem t) (hwmem t)
    · rw [List.length_append]
      rw [hAcard] at hτlen
      calc
        τ.length + w.length ≤ d * (Λ (d - 1)) ^ d * s + s := by omega
        _ = (1 + d * (Λ (d - 1)) ^ d) * s := by ring
    · intro p hp
      have hpA : p ∈ A := hAeq ▸ hp
      have h1 : Λ 0 ≤ ρn p := hAlarge p hpA
      have h2 : w.length ≤ s := by omega
      have h3 : w.length * T.infNorm ≤ s * T.infNorm := Nat.mul_le_mul_right _ h2
      have h4 : ρn p - w.length * T.infNorm ≤ ρ' p := hρ'low p hp
      have h5 : ρ p ≤ configInfNorm ρ := le_configInfNorm ρ p
      dsimp [Λ, extractSeq] at h1
      omega
  | succ r ih =>
    -- Case `n < d`: `R = Qᶜ \ A` has size `r + 1 ≥ 1`.
    intro A τ ρn hAsub hrem hτmem hτreach hτlen hAlarge
    let R : Set P := Qᶜ \ A
    have hRcard : R.ncard = r + 1 := hrem
    have hRne : R.Nonempty := (Set.ncard_pos (Set.toFinite R)).mp (by omega)
    have hdisj : Disjoint Q R := by
      rw [Set.disjoint_left]
      intro p hpQ hpR
      exact hpR.1 hpQ
    have hAcard_add : A.ncard + (r + 1) = d := by
      have h1 : (Qᶜ \ A).ncard + A.ncard = (Qᶜ : Set P).ncard :=
        Set.ncard_sdiff_add_ncard_of_subset hAsub (Set.toFinite _)
      omega
    have hr_lt_d : r < d := by omega
    have hΛr_le : (Λ r) ^ (r + 1) ≤ (Λ (d - 1)) ^ d := by
      have h1 : Λ r ≤ Λ (d - 1) := extractSeq_mono s T.infNorm (configInfNorm ρ) (by omega)
      have h2 : (Λ r) ^ (r + 1) ≤ (Λ (d - 1)) ^ (r + 1) := Nat.pow_le_pow_left h1 _
      have h3 : (Λ (d - 1)) ^ (r + 1) ≤ (Λ (d - 1)) ^ d :=
        Nat.pow_le_pow_right (extractSeq_pos _ _ _ _) (by omega)
      exact le_trans h2 h3
    let Q' : Set P := Q ∪ R
    have hQ'compl : ∀ p : P, p ∉ Q' ↔ p ∈ A := by
      intro p
      constructor
      · intro hp
        by_contra hpA
        have hpQ : p ∉ Q := fun h ↦ hp (Or.inl h)
        exact hp (Or.inr ⟨hpQ, hpA⟩)
      · intro hpA hpQ'
        rcases hpQ' with hpQ | ⟨_, hpnotA⟩
        · exact hAsub hpA hpQ
        · exact hpnotA hpA
    let C : Set (Q → ℕ) := (T.restrict Q).component (restrictConfig Q ρ)
    have hCfin : C.Finite := (PetriNet.isBottom_iff.mp hbot).1
    let M : Set (Q' → ℕ) :=
      {γ | (fun q : Q ↦ γ ⟨q.1, Or.inl q.2⟩) ∈ C ∧ ∀ p : P, (hp : p ∈ R) → γ ⟨p, Or.inr hp⟩ < Λ r}
    rcases ncard_restricted_box hdisj hCfin (Λ r) with ⟨hMfin, hMcard⟩
    change M.Finite at hMfin
    change M.ncard = s * (Λ r) ^ R.ncard at hMcard
    rw [hRcard] at hMcard
    have hρnQ_C : restrictConfig Q ρn ∈ C := by
      have hreachQ := T.reachable_restrict Q (PetriNet.reachable_iff.mpr ⟨τ, hτmem, hτreach⟩)
      exact PetriNet.mem_component_iff.mpr ⟨hreachQ, (PetriNet.isBottom_iff.mp hbot).2 _ hreachQ⟩
    have hρnQ'_Q : (fun q : Q ↦ restrictConfig Q' ρn ⟨q.1, Or.inl q.2⟩) = restrictConfig Q ρn := by
      funext q
      simp [restrictConfig_apply]
    have hmemC_of_reachQ' : ∀ (w : List (Transition P)) (γ : Q' → ℕ),
        (∀ t ∈ w, t ∈ T.transitions) →
        ReachWord (w.map (Transition.restrict Q')) (restrictConfig Q' ρn) γ →
        (fun q : Q ↦ γ ⟨q.1, Or.inl q.2⟩) ∈ C := by
      intro w γ hwmem hwreach
      have hsub : Q ⊆ Q' := Set.subset_union_left
      have hQ := reachWord_restrict_subset hsub hwreach
      rw [hρnQ'_Q] at hQ
      have hreach_γ : (T.restrict Q).Reachable (restrictConfig Q ρn)
          (fun q : Q ↦ γ ⟨q.1, Or.inl q.2⟩) := by
        rw [PetriNet.reachable_iff]
        refine ⟨w.map (Transition.restrict Q), ?_, hQ⟩
        intro t ht
        rcases List.mem_map.mp ht with ⟨t₀, ht₀, rfl⟩
        exact PetriNet.mem_restrict_iff.mpr ⟨t₀, hwmem t₀ ht₀, rfl⟩
      have hfromρ := (T.restrict Q).reachable_trans
        (PetriNet.mem_component_iff.mp hρnQ_C).1 hreach_γ
      exact PetriNet.mem_component_iff.mpr ⟨hfromρ, (PetriNet.isBottom_iff.mp hbot).2 _ hfromρ⟩
    -- Helper: lift any short run from `ρn|_{Q'}` of length `≤ M.ncard` to `P`.
    have hlift_short : ∀ (w : List (Transition P)) (γ : Q' → ℕ),
        (∀ t ∈ w, t ∈ T.transitions) → w.length ≤ s * (Λ r) ^ (r + 1) →
        ReachWord (w.map (Transition.restrict Q')) (restrictConfig Q' ρn) γ →
        ∃ β : P → ℕ, ReachWord w ρn β ∧ restrictConfig Q' β = γ ∧
          ∀ p ∈ A, Λ r ≤ β p := by
      intro w γ hwmem hwlen hwreach
      have hΛsucc : Λ (r + 1) = s * (Λ r) ^ (r + 1) * T.infNorm + Λ r := rfl
      have hlarge : ∀ p : P, p ∉ Q' → w.length * T.infNorm ≤ ρn p := by
        intro p hp
        have hpA : p ∈ A := (hQ'compl p).mp hp
        have h1 : Λ (r + 1) ≤ ρn p := hAlarge p hpA
        have h2 : w.length * T.infNorm ≤ s * (Λ r) ^ (r + 1) * T.infNorm :=
          Nat.mul_le_mul_right _ hwlen
        rw [hΛsucc] at h1
        omega
      rcases reachWord_lift_of_large hwmem hwreach hlarge with ⟨β, hβreach, hβQ', hβlow⟩
      refine ⟨β, hβreach, hβQ', fun p hpA ↦ ?_⟩
      have h1 : Λ (r + 1) ≤ ρn p := hAlarge p hpA
      have h2 : w.length * T.infNorm ≤ s * (Λ r) ^ (r + 1) * T.infNorm :=
        Nat.mul_le_mul_right _ hwlen
      have h3 : ρn p - w.length * T.infNorm ≤ β p := hβlow p ((hQ'compl p).mpr hpA)
      rw [hΛsucc] at h1
      have hsub : Λ r ≤ ρn p - w.length * T.infNorm :=
        Nat.le_sub_of_add_le (by omega)
      exact le_trans hsub h3
    by_cases hall : ∀ β : P → ℕ, T.Reachable ρn β → ∀ p ∈ R, β p < Λ r
    · -- Subcase A: all `T`-reachable configurations from `ρn` stay `< Λ r` on `R`.
      -- Prove that ALL `T|_{Q'}`-reachable configurations from `ρn|_{Q'}` belong to `M`.
      have hreach_sub_M : {γ | (T.restrict Q').Reachable (restrictConfig Q' ρn) γ} ⊆ M := by
        intro γ hγreach
        rcases PetriNet.reachable_iff.mp hγreach with ⟨wQ', hwQ'mem, hwQ'run⟩
        rcases exists_lift_word_restrict hwQ'mem with ⟨w, hwmem, hwmap, _⟩
        have hwrun : ReachWord (w.map (Transition.restrict Q')) (restrictConfig Q' ρn) γ :=
          hwmap.symm ▸ hwQ'run
        by_contra hnotM
        rcases hwrun.in_or_first_exit M with
          hin | hstart | ⟨uQ', tQ', _, μ, δ, hmap_eq, huQ', htQ', hδout, _⟩
        · exact hnotM hin.end_mem
        · have hnotR : ¬ ∀ p : P, (hp : p ∈ R) → restrictConfig Q' ρn ⟨p, Or.inr hp⟩ < Λ r :=
            fun hR ↦ hstart ⟨hρnQ'_Q.symm ▸ hρnQ_C, hR⟩
          push Not at hnotR
          rcases hnotR with ⟨p, hpR, hge⟩
          have hlt := hall ρn (T.reachable_refl ρn) p hpR
          rw [restrictConfig_apply] at hge
          dsimp at hge
          omega
        · rcases huQ'.exists_short hMfin with ⟨uQ'', huQ''len, huQ''sub, huQ''in⟩
          have huQ''mem : ∀ t ∈ uQ'', t ∈ (T.restrict Q').transitions := by
            intro t ht
            have hmem2 : t ∈ w.map (Transition.restrict Q') := by
              rw [hmap_eq]; exact List.mem_append_left _ (huQ''sub t ht)
            rcases List.mem_map.mp hmem2 with ⟨t₀, ht₀, rfl⟩
            exact PetriNet.mem_restrict_iff.mpr ⟨t₀, hwmem t₀ ht₀, rfl⟩
          have htQ'mem : tQ' ∈ (T.restrict Q').transitions := by
            have hmem2 : tQ' ∈ w.map (Transition.restrict Q') := by
              rw [hmap_eq]; exact List.mem_append_right _ (List.mem_cons_self ..)
            rcases List.mem_map.mp hmem2 with ⟨t₀, ht₀, rfl⟩
            exact PetriNet.mem_restrict_iff.mpr ⟨t₀, hwmem t₀ ht₀, rfl⟩
          rcases exists_lift_word_restrict huQ''mem with ⟨u, humem, humap, hulen⟩
          rcases PetriNet.mem_restrict_iff.mp htQ'mem with ⟨t₀, ht₀mem, rfl⟩
          have hu1_mem : ∀ t ∈ u ++ [t₀], t ∈ T.transitions := by
            intro t ht
            rcases List.mem_append.mp ht with h1 | h2
            · exact humem t h1
            · rw [List.mem_singleton.mp h2]; exact ht₀mem
          have hu1_len : (u ++ [t₀]).length ≤ s * (Λ r) ^ (r + 1) := by
            simp only [List.length_append, List.length_singleton, hulen]
            omega
          have hu1_run : ReachWord ((u ++ [t₀]).map (Transition.restrict Q'))
              (restrictConfig Q' ρn) δ := by
            rw [List.map_append, List.map_singleton, humap]
            exact huQ''in.toReachWord.comp (ReachWord.single htQ')
          rcases hlift_short (u ++ [t₀]) δ hu1_mem hu1_len hu1_run with
            ⟨β, hβrun, hβQ', _⟩
          have hδC := hmemC_of_reachQ' (u ++ [t₀]) δ hu1_mem hu1_run
          have hnotR : ¬ ∀ p : P, (hp : p ∈ R) → δ ⟨p, Or.inr hp⟩ < Λ r :=
            fun hR ↦ hδout ⟨hδC, hR⟩
          push Not at hnotR
          rcases hnotR with ⟨p, hpR, hge⟩
          have hlt := hall β (PetriNet.reachable_iff.mpr ⟨u ++ [t₀], hu1_mem, hβrun⟩) p hpR
          have hβp : β p = δ ⟨p, Or.inr hpR⟩ := by
            have := congr_fun hβQ' ⟨p, Or.inr hpR⟩
            simpa [restrictConfig_apply] using this
          omega
      have hXfin : {γ | (T.restrict Q').Reachable (restrictConfig Q' ρn) γ}.Finite :=
        hMfin.subset hreach_sub_M
      have hXcard : {γ | (T.restrict Q').Reachable (restrictConfig Q' ρn) γ}.ncard ≤
          s * (Λ r) ^ (r + 1) := by
        rw [← hMcard]
        exact Set.ncard_le_ncard hreach_sub_M hMfin
      rcases exists_bottom_in_finite_reachable hXfin with
        ⟨β', wQ', hwQ'mem, hwQ'len, hwQ'run, hbot', hcomp'⟩
      rcases exists_lift_word_restrict hwQ'mem with ⟨w, hwmem, hwmap, hwlen⟩
      have hwlen_le : w.length ≤ s * (Λ r) ^ (r + 1) := by omega
      rcases hlift_short w β' hwmem hwlen_le (hwmap.symm ▸ hwQ'run) with ⟨ρ', hwrun, hρ'Q', _⟩
      have hQss : Q ⊂ Q' := by
        refine ⟨Set.subset_union_left, ?_⟩
        intro hsub
        rcases hRne with ⟨p, hpR⟩
        exact hpR.1 (hsub (Or.inr hpR))
      refine ⟨τ ++ w, ρ', ?_, ?_, hτreach.comp hwrun, Or.inr ⟨Q', hQss, ?_, ?_⟩⟩
      · intro t ht; exact (List.mem_append.mp ht).elim (hτmem t) (hwmem t)
      · rw [List.length_append]
        have h1 : A.ncard + 1 ≤ d := by omega
        calc
          τ.length + w.length
              ≤ A.ncard * (Λ (d - 1)) ^ d * s + s * (Λ r) ^ (r + 1) := Nat.add_le_add hτlen hwlen_le
          _ ≤ A.ncard * (Λ (d - 1)) ^ d * s + s * (Λ (d - 1)) ^ d :=
            Nat.add_le_add_left (Nat.mul_le_mul_left s hΛr_le) _
          _ = (A.ncard + 1) * (Λ (d - 1)) ^ d * s := by ring
          _ ≤ d * (Λ (d - 1)) ^ d * s := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
          _ ≤ (1 + d * (Λ (d - 1)) ^ d) * s := by
            have : d * (Λ (d - 1)) ^ d ≤ 1 + d * (Λ (d - 1)) ^ d := Nat.le_add_left _ _
            exact Nat.mul_le_mul_right s this
      · rwa [hρ'Q']
      · rw [hρ'Q']
        calc
          ((T.restrict Q').component β').ncard ≤ s * (Λ r) ^ (r + 1) := le_trans hcomp' hXcard
          _ ≤ s * (Λ (d - 1)) ^ d := Nat.mul_le_mul_left s hΛr_le
          _ ≤ d * (Λ (d - 1)) ^ d * s := by
            rw [mul_comm s]
            exact Nat.mul_le_mul_right s (Nat.le_mul_of_pos_left _ hd_pos)
          _ ≤ (1 + d * (Λ (d - 1)) ^ d) * s :=
            Nat.mul_le_mul_right s (Nat.le_add_left _ _)
    · -- Subcase B: some reachable `β₀` achieves `β₀ p ≥ Λ r` for some `p ∈ R`.
      push Not at hall
      rcases hall with ⟨β₀, hβ₀reach, p₀, hp₀R, hβ₀p₀⟩
      rcases PetriNet.reachable_iff.mp hβ₀reach with ⟨σ₀, hσ₀mem, hσ₀run⟩
      have hrunQ' := hσ₀run.restrict Q'
      have hβ₀out : restrictConfig Q' β₀ ∉ M := by
        intro hM
        have hlt := hM.2 p₀ hp₀R
        rw [restrictConfig_apply] at hlt
        dsimp at hlt
        omega
      -- Extract a short word `w` from `ρn` of length `≤ s * (Λ r)^{r+1}` reaching some `ρnext`
      -- with `ρnext p ≥ Λ r` for some `p ∈ R` and `ρnext q ≥ Λ r` for all `q ∈ A`.
      have hstep_next : ∃ (w : List (Transition P)) (ρnext : P → ℕ) (pnext : P),
          (∀ t ∈ w, t ∈ T.transitions) ∧ w.length ≤ s * (Λ r) ^ (r + 1) ∧
          ReachWord w ρn ρnext ∧ pnext ∈ R ∧ Λ r ≤ ρnext pnext ∧
          ∀ p ∈ A, Λ r ≤ ρnext p := by
        rcases hrunQ'.in_or_first_exit M with
          hin | hstart | ⟨uQ', tQ', _, μ, δ, hmap_eq, huQ', htQ', hδout, _⟩
        · exact (hβ₀out hin.end_mem).elim
        · have hnotR : ¬ ∀ p : P, (hp : p ∈ R) → restrictConfig Q' ρn ⟨p, Or.inr hp⟩ < Λ r :=
            fun hR ↦ hstart ⟨hρnQ'_Q.symm ▸ hρnQ_C, hR⟩
          push Not at hnotR
          rcases hnotR with ⟨pnext, hpnextR, hge⟩
          rw [restrictConfig_apply] at hge
          refine ⟨[], ρn, pnext, by simp, Nat.zero_le _, ReachWord.refl ρn, hpnextR, hge, ?_⟩
          intro p hpA
          exact le_trans (extractSeq_mono s T.infNorm (configInfNorm ρ) (Nat.le_succ r))
            (hAlarge p hpA)
        · rcases huQ'.exists_short hMfin with ⟨uQ'', huQ''len, huQ''sub, huQ''in⟩
          have huQ''mem : ∀ t ∈ uQ'', t ∈ (T.restrict Q').transitions := by
            intro t ht
            have hmem2 : t ∈ σ₀.map (Transition.restrict Q') := by
              rw [hmap_eq]; exact List.mem_append_left _ (huQ''sub t ht)
            rcases List.mem_map.mp hmem2 with ⟨t₀, ht₀, rfl⟩
            exact PetriNet.mem_restrict_iff.mpr ⟨t₀, hσ₀mem t₀ ht₀, rfl⟩
          have htQ'mem : tQ' ∈ (T.restrict Q').transitions := by
            have hmem2 : tQ' ∈ σ₀.map (Transition.restrict Q') := by
              rw [hmap_eq]; exact List.mem_append_right _ (List.mem_cons_self ..)
            rcases List.mem_map.mp hmem2 with ⟨t₀, ht₀, rfl⟩
            exact PetriNet.mem_restrict_iff.mpr ⟨t₀, hσ₀mem t₀ ht₀, rfl⟩
          rcases exists_lift_word_restrict huQ''mem with ⟨u, humem, humap, hulen⟩
          rcases PetriNet.mem_restrict_iff.mp htQ'mem with ⟨t₀, ht₀mem, rfl⟩
          have hu1_mem : ∀ t ∈ u ++ [t₀], t ∈ T.transitions := by
            intro t ht
            rcases List.mem_append.mp ht with h1 | h2
            · exact humem t h1
            · rw [List.mem_singleton.mp h2]; exact ht₀mem
          have hu1_len : (u ++ [t₀]).length ≤ s * (Λ r) ^ (r + 1) := by
            simp only [List.length_append, List.length_singleton, hulen]
            omega
          have hu1_run : ReachWord ((u ++ [t₀]).map (Transition.restrict Q'))
              (restrictConfig Q' ρn) δ := by
            rw [List.map_append, List.map_singleton, humap]
            exact huQ''in.toReachWord.comp (ReachWord.single htQ')
          rcases hlift_short (u ++ [t₀]) δ hu1_mem hu1_len hu1_run with
            ⟨ρnext, hnextrun, hnextQ', hnextA⟩
          have hδC := hmemC_of_reachQ' (u ++ [t₀]) δ hu1_mem hu1_run
          have hnotR : ¬ ∀ p : P, (hp : p ∈ R) → δ ⟨p, Or.inr hp⟩ < Λ r :=
            fun hR ↦ hδout ⟨hδC, hR⟩
          push Not at hnotR
          rcases hnotR with ⟨pnext, hpnextR, hge⟩
          have hnextp : ρnext pnext = δ ⟨pnext, Or.inr hpnextR⟩ := by
            have := congr_fun hnextQ' ⟨pnext, Or.inr hpnextR⟩
            simpa [restrictConfig_apply] using this
          exact ⟨u ++ [t₀], ρnext, pnext, hu1_mem, hu1_len, hnextrun, hpnextR, hnextp ▸ hge, hnextA⟩
      rcases hstep_next with ⟨w, ρnext, pnext, hwmem, hwlen, hwrun, hpnextR, hpnext_ge, hnextA⟩
      let A' : Set P := insert pnext A
      have hA'sub : A' ⊆ Qᶜ := Set.insert_subset hpnextR.1 hAsub
      have hpnext_notA : pnext ∉ A := hpnextR.2
      have hA'card : A'.ncard = A.ncard + 1 :=
        Set.ncard_insert_of_notMem hpnext_notA (Set.toFinite A)
      have hrem' : (Qᶜ \ A').ncard = r := by
        have h1 : (Qᶜ \ A').ncard + A'.ncard = d :=
          Set.ncard_sdiff_add_ncard_of_subset hA'sub (Set.toFinite _)
        omega
      have hlen' : (τ ++ w).length ≤ A'.ncard * (Λ (d - 1)) ^ d * s := by
        rw [List.length_append, hA'card]
        calc
          τ.length + w.length
              ≤ A.ncard * (Λ (d - 1)) ^ d * s + s * (Λ r) ^ (r + 1) := Nat.add_le_add hτlen hwlen
          _ ≤ A.ncard * (Λ (d - 1)) ^ d * s + s * (Λ (d - 1)) ^ d :=
            Nat.add_le_add_left (Nat.mul_le_mul_left s hΛr_le) _
          _ = (A.ncard + 1) * (Λ (d - 1)) ^ d * s := by ring
      have hA'large : ∀ p ∈ A', Λ r ≤ ρnext p := by
        intro p hp
        rcases Set.mem_insert_iff.mp hp with rfl | hpA
        · exact hpnext_ge
        · exact hnextA p hpA
      exact ih A' (τ ++ w) ρnext hA'sub hrem'
        (fun t ht ↦ (List.mem_append.mp ht).elim (hτmem t) (hwmem t))
        (hτreach.comp hwrun) hlen' hA'large

/-! ### Theorem `thm:extract` (`main.tex:294-304, 343-373`) -/

/-- Theorem `thm:extract` (`main.tex:294-304`): for any `P`-Petri net `T` and `P`-configuration `ρ`,
with `d = |P|` and `b = extractBound d ‖T‖_∞ ‖ρ‖_∞`, there exist words `σ, w ∈ T*`, a subset
`Q ⊆ P`, and configurations `α, β` such that `ρ →^σ α →^w β`, `α|_Q = β|_Q`, `α(p) < β(p)` for
every `p ∈ P \ Q`, `α|_Q` is `T|_Q`-bottom, `|Comp_{T|_Q}(α|_Q)| ≤ b`, and
`|σ|, |w|, d · ‖α‖_∞, d · ‖β‖_∞ ≤ b`. -/
theorem extract_bottom_config {P : Type u} [Fintype P] (T : PetriNet P) (ρ : P → ℕ) :
    ∃ (σ w : List (Transition P)) (Q : Set P) (α β : P → ℕ),
      (∀ t ∈ σ, t ∈ T.transitions) ∧
      (∀ t ∈ w, t ∈ T.transitions) ∧
      ReachWord σ ρ α ∧
      ReachWord w α β ∧
      restrictConfig Q α = restrictConfig Q β ∧
      (∀ p : P, p ∉ Q → α p < β p) ∧
      (T.restrict Q).IsBottom (restrictConfig Q α) ∧
      ((T.restrict Q).component (restrictConfig Q α)).ncard ≤
        extractBound (Fintype.card P) T.infNorm (configInfNorm ρ) ∧
      σ.length ≤ extractBound (Fintype.card P) T.infNorm (configInfNorm ρ) ∧
      w.length ≤ extractBound (Fintype.card P) T.infNorm (configInfNorm ρ) ∧
      Fintype.card P * configInfNorm α ≤
        extractBound (Fintype.card P) T.infNorm (configInfNorm ρ) ∧
      Fintype.card P * configInfNorm β ≤
        extractBound (Fintype.card P) T.infNorm (configInfNorm ρ) := by
  classical
  set d := Fintype.card P
  set b := extractBound d T.infNorm (configInfNorm ρ)
  by_cases hd0 : d = 0
  · have hEmpty : IsEmpty P := Fintype.card_eq_zero_iff.mp hd0
    have hbot0 : (T.restrict ∅).IsBottom (restrictConfig ∅ ρ) := by
      rw [PetriNet.isBottom_iff]
      refine ⟨Set.toFinite _, fun β _ ↦ ?_⟩
      have heq : β = restrictConfig ∅ ρ := by funext q; exact hEmpty.elim q.1
      rw [heq]
      exact (T.restrict ∅).reachable_refl _
    have hcard0 : ((T.restrict ∅).component (restrictConfig ∅ ρ)).ncard ≤ 1 := by
      have hsub : (T.restrict ∅).component (restrictConfig ∅ ρ) ⊆ {restrictConfig ∅ ρ} := by
        intro β _; funext q; exact hEmpty.elim q.1
      exact le_trans (Set.ncard_le_ncard hsub (Set.finite_singleton _)) (by simp)
    have hb_ge1 : 1 ≤ b := by
      dsimp [b, extractBound]
      exact Nat.one_le_pow _ _ (by omega)
    refine ⟨[], [], ∅, ρ, ρ, by simp, by simp, ReachWord.refl ρ, ReachWord.refl ρ, rfl,
      fun p _ ↦ hEmpty.elim p, hbot0, le_trans hcard0 hb_ge1, Nat.zero_le _, Nat.zero_le _,
      by simp [hd0], by simp [hd0]⟩
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
  let a := (1 + d) * (2 + 2 * T.infNorm + configInfNorm ρ) ^ (d ^ d)
  let h := 2 + d ^ d
  have ha_ge : 2 ≤ a := by
    have h1 : 2 ≤ 1 + d := by omega
    have h2 : 1 ≤ (2 + 2 * T.infNorm + configInfNorm ρ) ^ (d ^ d) := Nat.one_le_pow _ _ (by omega)
    exact le_trans h1 (Nat.le_mul_of_pos_right _ h2)
  have hpow_d : 1 ≤ d ^ d := Nat.one_le_pow _ _ hd_pos
  have hh_ge : 3 ≤ h := by dsimp [h]; omega
  -- Key arithmetic step from `main.tex:363-370`.
  have hstep_bound : ∀ (i d' s' r' : ℕ), d' ≤ d → s' ≤ a ^ (h ^ i) →
      r' ≤ (1 + T.infNorm) * a ^ (h ^ i) →
      extractStepBound d' s' T.infNorm r' ≤ a ^ (h ^ (i + 1)) := by
    intro i d' s' r' hd' hs' hr'
    set A := a ^ (h ^ i)
    have hA_pos : 1 ≤ A := Nat.one_le_pow _ _ (by omega)
    have hd'pow : d' ^ d' ≤ d ^ d := by
      by_cases h0 : d' = 0
      · simp [h0, hpow_d]
      · exact le_trans (Nat.pow_le_pow_left hd' d') (Nat.pow_le_pow_right hd_pos hd')
    have hinner : 1 + s' * T.infNorm + r' ≤ (2 + 2 * T.infNorm) * A := by
      have h1 : s' * T.infNorm ≤ A * T.infNorm := Nat.mul_le_mul_right _ hs'
      calc
        1 + s' * T.infNorm + r'
            ≤ A + A * T.infNorm + (1 + T.infNorm) * A := by omega
        _ = (2 + 2 * T.infNorm) * A := by ring
    have hbase_le : (2 + 2 * T.infNorm) ^ (d ^ d) * (1 + d) ≤ a := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left (1 + d)
        (Nat.pow_le_pow_left (by omega : 2 + 2 * T.infNorm ≤ 2 + 2 * T.infNorm + configInfNorm ρ) _)
    have hpow_inner : (1 + s' * T.infNorm + r') ^ (d' ^ d') ≤
        (2 + 2 * T.infNorm) ^ (d ^ d) * A ^ (d ^ d) := by
      have h1 : (1 + s' * T.infNorm + r') ^ (d' ^ d') ≤ ((2 + 2 * T.infNorm) * A) ^ (d' ^ d') :=
        Nat.pow_le_pow_left hinner _
      have h2 : ((2 + 2 * T.infNorm) * A) ^ (d' ^ d') ≤ ((2 + 2 * T.infNorm) * A) ^ (d ^ d) :=
        Nat.pow_le_pow_right (by nlinarith) hd'pow
      calc
        (1 + s' * T.infNorm + r') ^ (d' ^ d')
            ≤ ((2 + 2 * T.infNorm) * A) ^ (d' ^ d') := h1
        _ ≤ ((2 + 2 * T.infNorm) * A) ^ (d ^ d) := h2
        _ = (2 + 2 * T.infNorm) ^ (d ^ d) * A ^ (d ^ d) := mul_pow _ _ _
    have hbig_ge1 : 1 ≤ (2 + 2 * T.infNorm) ^ (d ^ d) * A ^ (d ^ d) :=
      Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ hA_pos)
    have hexp_le : 1 + h ^ i * (d ^ d + 1) ≤ h ^ (i + 1) := by
      have hhi : 1 ≤ h ^ i := Nat.one_le_pow _ _ (by omega)
      calc
        1 + h ^ i * (d ^ d + 1) ≤ h ^ i + h ^ i * (d ^ d + 1) := Nat.add_le_add_right hhi _
        _ = h ^ i * (2 + d ^ d) := by ring
        _ = h ^ (i + 1) := (pow_succ h i).symm
    calc
      extractStepBound d' s' T.infNorm r'
          = (1 + d' * (1 + s' * T.infNorm + r') ^ (d' ^ d')) * s' := rfl
      _ ≤ (1 + d * ((2 + 2 * T.infNorm) ^ (d ^ d) * A ^ (d ^ d))) * A :=
        Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul hd' hpow_inner) 1) hs'
      _ ≤ ((2 + 2 * T.infNorm) ^ (d ^ d) * A ^ (d ^ d) +
          d * ((2 + 2 * T.infNorm) ^ (d ^ d) * A ^ (d ^ d))) * A :=
        Nat.mul_le_mul_right A (Nat.add_le_add_right hbig_ge1 _)
      _ = ((2 + 2 * T.infNorm) ^ (d ^ d) * (1 + d)) * (A ^ (d ^ d) * A) := by ring
      _ ≤ a * (A ^ (d ^ d) * A) := Nat.mul_le_mul_right _ hbase_le
      _ = a * A ^ (d ^ d + 1) := by rw [pow_succ]
      _ = a * a ^ (h ^ i * (d ^ d + 1)) := by dsimp [A]; rw [← pow_mul]
      _ = a ^ (1 + h ^ i * (d ^ d + 1)) := by rw [← pow_succ', add_comm]
      _ ≤ a ^ (h ^ (i + 1)) := Nat.pow_le_pow_right (by omega) hexp_le
  -- Bound on `a^{1 + h^{d+1}} ≤ b` (`main.tex:372`).
  have ha_le_b : a ^ (1 + h ^ (d + 1)) ≤ b := by
    have h1d : 1 + d ≤ 2 ^ (d ^ d) := by
      have h1 : 1 + d ≤ 2 ^ d := by
        induction d with
        | zero => simp
        | succ k ihk =>
          cases k with
          | zero => simp
          | succ m =>
            have h2 : 1 + (m + 1) ≤ 2 ^ (m + 1) := ihk
            have : 2 ^ (m + 1) ≥ 2 := by
              have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ m + 1)
              omega
            rw [pow_succ]
            omega
      have h2 : d ≤ d ^ d := le_self_pow₀ hd_pos hd0
      exact le_trans h1 (Nat.pow_le_pow_right (by decide) h2)
    have ha_le : a ≤ (4 + 4 * T.infNorm + 2 * configInfNorm ρ) ^ (d ^ d) := by
      calc
        a = (1 + d) * (2 + 2 * T.infNorm + configInfNorm ρ) ^ (d ^ d) := rfl
        _ ≤ 2 ^ (d ^ d) * (2 + 2 * T.infNorm + configInfNorm ρ) ^ (d ^ d) :=
          Nat.mul_le_mul_right _ h1d
        _ = (2 * (2 + 2 * T.infNorm + configInfNorm ρ)) ^ (d ^ d) := (mul_pow _ _ _).symm
        _ = (4 + 4 * T.infNorm + 2 * configInfNorm ρ) ^ (d ^ d) := by ring_nf
    calc
      a ^ (1 + h ^ (d + 1))
          ≤ ((4 + 4 * T.infNorm + 2 * configInfNorm ρ) ^ (d ^ d)) ^ (1 + h ^ (d + 1)) :=
        Nat.pow_le_pow_left ha_le _
      _ = b := by rw [← pow_mul]; rfl
  have hdT_le_a : d * (1 + T.infNorm) ≤ a := by
    have h1 : d ≤ 1 + d := Nat.le_add_left d 1
    have h2 : 1 + T.infNorm ≤ (2 + 2 * T.infNorm + configInfNorm ρ) ^ (d ^ d) :=
      le_trans (by omega) (le_self_pow₀ (by omega) (by omega))
    exact Nat.mul_le_mul h1 h2
  -- Reverse induction on `rem = |Qᶜ|` building the increasing chain `Q_0 ⊂ Q_1 ⊂ ... ⊂ Q_n`.
  suffices hchain : ∀ (rem : ℕ) (i : ℕ) (Q : Set P) (τ : List (Transition P)) (ρi : P → ℕ),
      (Qᶜ : Set P).ncard = rem →
      i + rem ≤ d →
      (∀ t ∈ τ, t ∈ T.transitions) →
      ReachWord τ ρ ρi →
      τ.length ≤ i * a ^ (h ^ i) →
      (T.restrict Q).IsBottom (restrictConfig Q ρi) →
      ((T.restrict Q).component (restrictConfig Q ρi)).ncard ≤ a ^ (h ^ i) →
      configInfNorm ρi ≤ (1 + T.infNorm) * a ^ (h ^ i) →
      ∃ (σ w : List (Transition P)) (Q_out : Set P) (α β : P → ℕ),
        (∀ t ∈ σ, t ∈ T.transitions) ∧ (∀ t ∈ w, t ∈ T.transitions) ∧
        ReachWord σ ρ α ∧ ReachWord w α β ∧
        restrictConfig Q_out α = restrictConfig Q_out β ∧
        (∀ p : P, p ∉ Q_out → α p < β p) ∧
        (T.restrict Q_out).IsBottom (restrictConfig Q_out α) ∧
        ((T.restrict Q_out).component (restrictConfig Q_out α)).ncard ≤ b ∧
        σ.length ≤ b ∧ w.length ≤ b ∧
        d * configInfNorm α ≤ b ∧ d * configInfNorm β ≤ b by
    have hbot0 : (T.restrict (∅ : Set P)).IsBottom (restrictConfig (∅ : Set P) ρ) := by
      rw [PetriNet.isBottom_iff]
      refine ⟨Set.toFinite _, fun β _ ↦ ?_⟩
      have heq : β = restrictConfig (∅ : Set P) ρ := by funext q; exact q.2.elim
      rw [heq]
      exact (T.restrict (∅ : Set P)).reachable_refl _
    have hcard0 : ((T.restrict (∅ : Set P)).component (restrictConfig (∅ : Set P) ρ)).ncard ≤
        a ^ (h ^ 0) := by
      have hsub : (T.restrict (∅ : Set P)).component (restrictConfig (∅ : Set P) ρ) ⊆
          {restrictConfig (∅ : Set P) ρ} := by
        intro β _; funext q; exact q.2.elim
      have hle1 : ((T.restrict (∅ : Set P)).component (restrictConfig (∅ : Set P) ρ)).ncard ≤ 1 :=
        le_trans (Set.ncard_le_ncard hsub (Set.finite_singleton _)) (by simp)
      simp only [pow_zero, pow_one]
      omega
    have hnorm0 : configInfNorm ρ ≤ (1 + T.infNorm) * a ^ (h ^ 0) := by
      simp only [pow_zero, pow_one]
      have h1 : configInfNorm ρ ≤ a := by
        have h2 : configInfNorm ρ ≤ (2 + 2 * T.infNorm + configInfNorm ρ) ^ (d ^ d) :=
          le_trans (by omega) (le_self_pow₀ (by omega) (by omega))
        exact le_trans h2 (Nat.le_mul_of_pos_left _ (by omega))
      exact le_trans h1 (Nat.le_mul_of_pos_left _ (by omega))
    have hcompl0 : ((∅ : Set P)ᶜ : Set P).ncard = d := by
      rw [Set.compl_empty, Set.ncard_univ, Nat.card_eq_fintype_card]
    exact hchain d 0 ∅ [] ρ hcompl0 (by omega) (by simp) (ReachWord.refl ρ) (by simp)
      hbot0 hcard0 hnorm0
  intro rem
  induction rem using Nat.strong_induction_on with
  | ind rem ih =>
    intro i Q τ ρi hrem hid hτmem hτreach hτlen hboti hcardi hnormi
    rcases extract_step T ρi Q hboti with ⟨w, ρnext, hwmem, hwlen, hwreach, hcases⟩
    have hw_bound : w.length ≤ a ^ (h ^ (i + 1)) :=
      le_trans hwlen (hstep_bound i (Qᶜ : Set P).ncard _ _ (by omega) hcardi hnormi)
    have hnorm_next : configInfNorm ρnext ≤ (1 + T.infNorm) * a ^ (h ^ (i + 1)) := by
      have hgrow := hwreach.infNorm_le hwmem
      have h1 : (1 + T.infNorm) * a ^ (h ^ i) ≤ a ^ (h ^ (i + 1)) := by
        have hT_le_a : 1 + T.infNorm ≤ a := le_trans (Nat.le_mul_of_pos_left _ hd_pos) hdT_le_a
        have hexp : 1 + h ^ i ≤ h ^ (i + 1) := by
          have hhi : 1 ≤ h ^ i := Nat.one_le_pow _ _ (by omega)
          rw [pow_succ]
          nlinarith
        calc
          (1 + T.infNorm) * a ^ (h ^ i) ≤ a * a ^ (h ^ i) := Nat.mul_le_mul_right _ hT_le_a
          _ = a ^ (1 + h ^ i) := by rw [← pow_succ', add_comm]
          _ ≤ a ^ (h ^ (i + 1)) := Nat.pow_le_pow_right (by omega) hexp
      calc
        configInfNorm ρnext ≤ configInfNorm ρi + w.length * T.infNorm := hgrow
        _ ≤ (1 + T.infNorm) * a ^ (h ^ i) + a ^ (h ^ (i + 1)) * T.infNorm :=
          Nat.add_le_add hnormi (Nat.mul_le_mul_right _ hw_bound)
        _ ≤ a ^ (h ^ (i + 1)) + a ^ (h ^ (i + 1)) * T.infNorm := Nat.add_le_add_right h1 _
        _ = (1 + T.infNorm) * a ^ (h ^ (i + 1)) := by ring
    rcases hcases with ⟨hQeq, hstrict⟩ | ⟨Q', hQss, hbot', hcard'⟩
    · -- First case: terminate with `α = ρi`, `β = ρnext`, `σ = τ`, `w = w`, `Q_out = Q`.
      have hi_le_d : i ≤ d := by omega
      have hhi_le : h ^ i ≤ h ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hhi1_le : h ^ (i + 1) ≤ h ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have ha_pow_le : a ^ (h ^ (i + 1)) ≤ a ^ (1 + h ^ (d + 1)) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have ha_powi_le : a ^ (h ^ i) ≤ a ^ (1 + h ^ (d + 1)) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hτ_le_b : τ.length ≤ b := by
        have hda : d ≤ a :=
          le_trans (Nat.le_mul_of_pos_right d (by omega : 1 ≤ 1 + T.infNorm)) hdT_le_a
        calc
          τ.length ≤ i * a ^ (h ^ i) := hτlen
          _ ≤ d * a ^ (h ^ (d + 1)) :=
            Nat.mul_le_mul hi_le_d (Nat.pow_le_pow_right (by omega) hhi_le)
          _ ≤ a * a ^ (h ^ (d + 1)) := Nat.mul_le_mul_right _ hda
          _ = a ^ (1 + h ^ (d + 1)) := by rw [← pow_succ', add_comm]
          _ ≤ b := ha_le_b
      have hα_le_b : d * configInfNorm ρi ≤ b := by
        calc
          d * configInfNorm ρi ≤ d * ((1 + T.infNorm) * a ^ (h ^ i)) :=
            Nat.mul_le_mul_left d hnormi
          _ = (d * (1 + T.infNorm)) * a ^ (h ^ i) := by ring
          _ ≤ a * a ^ (h ^ (d + 1)) :=
            Nat.mul_le_mul hdT_le_a (Nat.pow_le_pow_right (by omega) hhi_le)
          _ = a ^ (1 + h ^ (d + 1)) := by rw [← pow_succ', add_comm]
          _ ≤ b := ha_le_b
      have hβ_le_b : d * configInfNorm ρnext ≤ b := by
        calc
          d * configInfNorm ρnext ≤ d * ((1 + T.infNorm) * a ^ (h ^ (i + 1))) :=
            Nat.mul_le_mul_left d hnorm_next
          _ = (d * (1 + T.infNorm)) * a ^ (h ^ (i + 1)) := by ring
          _ ≤ a * a ^ (h ^ (d + 1)) :=
            Nat.mul_le_mul hdT_le_a (Nat.pow_le_pow_right (by omega) hhi1_le)
          _ = a ^ (1 + h ^ (d + 1)) := by rw [← pow_succ', add_comm]
          _ ≤ b := ha_le_b
      exact ⟨τ, w, Q, ρi, ρnext, hτmem, hwmem, hτreach, hwreach, hQeq.symm, hstrict, hboti,
        le_trans hcardi (le_trans ha_powi_le ha_le_b), hτ_le_b,
        le_trans hw_bound (le_trans ha_pow_le ha_le_b), hα_le_b, hβ_le_b⟩
    · -- Second case: strictly enlarge `Q` to `Q'` and recurse.
      have hcompl_ss : Q'ᶜ ⊂ Qᶜ :=
        Set.ssubset_iff_subset_ne.mpr ⟨Set.compl_subset_compl.mpr hQss.1,
          fun heq ↦ hQss.2 (Set.compl_subset_compl.mp heq.symm.subset)⟩
      have hrem'_lt : (Q'ᶜ : Set P).ncard < rem := by
        rw [← hrem]
        exact Set.ncard_lt_ncard hcompl_ss (Set.toFinite _)
      have hcard'_bound : ((T.restrict Q').component (restrictConfig Q' ρnext)).ncard ≤
          a ^ (h ^ (i + 1)) :=
        le_trans hcard' (hstep_bound i (Qᶜ : Set P).ncard _ _ (by omega) hcardi hnormi)
      have hτw_len : (τ ++ w).length ≤ (i + 1) * a ^ (h ^ (i + 1)) := by
        rw [List.length_append]
        have hmono : a ^ (h ^ i) ≤ a ^ (h ^ (i + 1)) :=
          Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (Nat.le_succ i))
        calc
          τ.length + w.length ≤ i * a ^ (h ^ i) + a ^ (h ^ (i + 1)) :=
            Nat.add_le_add hτlen hw_bound
          _ ≤ i * a ^ (h ^ (i + 1)) + a ^ (h ^ (i + 1)) :=
            Nat.add_le_add_right (Nat.mul_le_mul_left i hmono) _
          _ = (i + 1) * a ^ (h ^ (i + 1)) := by ring
      exact ih (Q'ᶜ : Set P).ncard hrem'_lt (i + 1) Q' (τ ++ w) ρnext rfl (by omega)
        (fun t ht ↦ (List.mem_append.mp ht).elim (hτmem t) (hwmem t))
        (hτreach.comp hwreach) hτw_len hbot' hcard'_bound hnorm_next

end Papers.arxiv_2109_15171
