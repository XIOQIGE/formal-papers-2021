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

public import Papers.arxiv_2109_15171.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Small Stable Configurations and Rackoff's Coverability Bound

This module formalizes Section 5 (`sec:stab`, `main.tex:238-285`) and Appendix A
(`main.tex:585-602`) of Jérôme Leroux, *"State Complexity of Protocols With Leaders"*
(`arXiv:2109.15171`).

## Main results

* `isStabilized_iff_isZeroStable` (`lem:stable`, `main.tex:240-245`): a configuration is
  `(T, γ⁻¹({0}))`-stabilized iff it is `0`-output stable.
* `reachWord_lift_of_large` (`lem:large`, `main.tex:253-258`): lifting a restricted firing
  sequence `α|_Q →^{σ|_Q} ρ` to `P` when `α(p) ≥ |σ| · ‖T‖_∞` for all `p ∈ P \ Q`.
* `exists_short_cover_word` (`lem:rackoff`, `main.tex:266-271`): Rackoff's doubly-exponential
  coverability length bound `(‖ρ‖_∞ + ‖T‖_∞)^{|P|^{|P|}}`.
* `isStabilized_of_restrict_le` (`lem:basis`, `main.tex:275-280`): `(T, F)`-stabilized
  configurations are characterized by their small coordinates `< h`.
-/

public section

namespace Papers.arxiv_2109_15171

universe u

/-! ### Lemma `lem:stable` (`main.tex:240-245`) -/

/-- Lemma `lem:stable` (`main.tex:240-245`): for a Petri net `T` and output function `γ`, a
configuration is `(T, γ⁻¹({0}))`-stabilized iff it is `0`-output stable under `T.Reachable`. -/
theorem isStabilized_iff_isZeroStable {P : Type u} (T : PetriNet P) (γ : P → Output)
    (ρ : P → ℕ) :
    T.IsStabilized (γ ⁻¹' {Output.zero}) ρ ↔ IsZeroStable T.Reachable γ ρ := by
  rw [PetriNet.isStabilized_iff, isZeroStable_iff]
  constructor
  · intro hstab β hreach j hj
    rcases mem_configOutput_iff.mp hj with ⟨p, hp, rfl⟩
    by_contra hne
    have hmem : p ∉ γ ⁻¹' {Output.zero} := by simpa using hne
    have hzero := hstab β hreach p hmem
    omega
  · intro hzero β hreach p hp
    by_contra hne
    have hpos : 0 < β p := Nat.pos_of_ne_zero hne
    have hmem : γ p ∈ configOutput γ β := mem_configOutput_iff.mpr ⟨p, hpos, rfl⟩
    have hsub := hzero β hreach hmem
    exact hp hsub

/-- Protocol specialization of Lemma `lem:stable`: when `prot.rel = T.Reachable`, `(T, F)`-
stabilization for `F = prot.output ⁻¹' {0}` coincides with `0`-output stability. -/
theorem protocol_isStabilized_iff_isZeroStable {P : Type u} (prot : Protocol P) (T : PetriNet P)
    (hrel : prot.rel = T.Reachable) (ρ : P → ℕ) :
    T.IsStabilized (prot.output ⁻¹' {Output.zero}) ρ ↔
      IsZeroStable prot.rel prot.output ρ := by
  rw [hrel]
  exact isStabilized_iff_isZeroStable T prot.output ρ

/-! ### Lemma `lem:large` (`main.tex:253-258`) -/

/-- Lemma `lem:large` (`main.tex:253-258`): if `α|_Q →^{σ|_Q} ρ` for a transition word `σ` in a
`P`-Petri net `T` and `α(p) ≥ |σ| · ‖T‖_∞` for all `p ∈ P \ Q`, then `σ` fires from `α` to a
configuration `β` satisfying `β|_Q = ρ` and `β(p) ≥ α(p) - |σ| · ‖T‖_∞` for all `p ∈ P \ Q`. -/
theorem reachWord_lift_of_large {P : Type u} [Fintype P] {T : PetriNet P} {Q : Set P}
    {σ : List (Transition P)} (hσ : ∀ t ∈ σ, t ∈ T.transitions)
    {α : P → ℕ} {ρ : Q → ℕ}
    (hreach : ReachWord (σ.map (Transition.restrict Q)) (restrictConfig Q α) ρ)
    (hlarge : ∀ p : P, p ∉ Q → σ.length * T.infNorm ≤ α p) :
    ∃ β : P → ℕ, ReachWord σ α β ∧ restrictConfig Q β = ρ ∧
      ∀ p : P, p ∉ Q → α p - σ.length * T.infNorm ≤ β p := by
  induction σ generalizing α with
  | nil =>
    rw [List.map_nil, reachWord_nil_iff] at hreach
    refine ⟨α, ReachWord.refl α, hreach, fun p _ ↦ by simp⟩
  | cons t σ ih =>
    rw [List.map_cons, reachWord_cons_iff] at hreach
    rcases hreach with ⟨μ, hstepQ, hrestQ⟩
    have ht_mem : t ∈ T.transitions := hσ t (List.mem_cons_self ..)
    have ht_norm : t.infNorm ≤ T.infNorm := T.le_infNorm ht_mem
    have hsrc_le : t.src ≤ α := by
      intro p
      by_cases hp : p ∈ Q
      · have hq := hstepQ.src_le ⟨p, hp⟩
        rwa [Transition.restrict_src, restrictConfig_apply, restrictConfig_apply] at hq
      · have hlp := hlarge p hp
        simp only [List.length_cons, Nat.add_mul, one_mul] at hlp
        exact le_trans (t.src_le_infNorm p)
          (le_trans ht_norm (le_trans (Nat.le_add_left _ _) hlp))
    let α₁ : P → ℕ := fun p ↦ α p - t.src p + t.tgt p
    have hstep : Step t α α₁ := step_of_src_le hsrc_le
    have hα₁Q : restrictConfig Q α₁ = μ := (hstep.restrict Q).unique hstepQ
    have hlarge₁ : ∀ p : P, p ∉ Q → σ.length * T.infNorm ≤ α₁ p := by
      intro p hp
      have hlp := hlarge p hp
      have hsrcp : t.src p ≤ T.infNorm := le_trans (t.src_le_infNorm p) ht_norm
      simp only [List.length_cons, Nat.add_mul, one_mul] at hlp
      dsimp [α₁]
      omega
    rcases ih (fun t' ht' ↦ hσ t' (List.mem_cons_of_mem _ ht')) (hα₁Q.symm ▸ hrestQ) hlarge₁ with
      ⟨β, hreach₁, hβQ, hlow₁⟩
    refine ⟨β, reachWord_cons_iff.mpr ⟨α₁, hstep, hreach₁⟩, hβQ, ?_⟩
    intro p hp
    have hlowp := hlow₁ p hp
    have hsrcp : t.src p ≤ T.infNorm := le_trans (t.src_le_infNorm p) ht_norm
    simp only [List.length_cons, Nat.add_mul, one_mul]
    dsimp [α₁] at hlowp
    omega

/-! ### Lemma `lem:rackoff` (`main.tex:266-271` and Appendix A `main.tex:585-602`) -/

/-- Rackoff's recursive length bound `λ_0 = 0`, `λ_{d+1} = (r + s · λ_d)^{d+1} + λ_d`. -/
private def rackoffBound (r s : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => (r + s * rackoffBound r s d) ^ (d + 1) + rackoffBound r s d

/-- Elementary binomial lower bound `(d + 1)^d ≥ 2 · d^d + 1` for `d ≥ 2`. -/
private theorem succ_pow_ge_two_mul_pow_add_one {d : ℕ} (hd : 2 ≤ d) :
    2 * d ^ d + 1 ≤ (d + 1) ^ d := by
  have hbinom := add_pow d 1 d
  have hsub : ({0, d - 1, d} : Finset ℕ) ⊆ Finset.range (d + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_range]
    omega
  have hsum : ∑ k ∈ ({0, d - 1, d} : Finset ℕ), d ^ k * 1 ^ (d - k) * d.choose k ≤
      (d + 1) ^ d := by
    rw [hbinom]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
  have h01 : (0 : ℕ) ∉ ({d - 1, d} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have h12 : d - 1 ≠ d := by omega
  rw [Finset.sum_insert h01, Finset.sum_pair h12] at hsum
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.choose_self] at hsum
  have hch : d.choose (d - 1) = d := by
    rw [← Nat.choose_symm (by omega : d - 1 ≤ d)]
    have hsub1 : d - (d - 1) = 1 := by omega
    rw [hsub1, Nat.choose_one_right]
  rw [hch] at hsum
  have hpow : d ^ (d - 1) * d = d ^ d := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  omega

/-- Appendix A arithmetic bound: `rackoffBound r s d ≤ (r + s)^{d^d}` for `r, s, d ≥ 1`. -/
private theorem rackoffBound_le {r s d : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hd : 1 ≤ d) :
    rackoffBound r s d ≤ (r + s) ^ (d ^ d) := by
  induction d with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero =>
      simp [rackoffBound]
    | succ d =>
      cases d with
      | zero =>
        simp only [rackoffBound, mul_zero, add_zero, Nat.zero_add, pow_one]
        have h1 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right hr (by decide)
        have h2 : 2 * r ^ 2 * s ≤ 4 * r ^ 3 * s := by nlinarith
        have h3 : r ^ 2 * s ^ 2 ≤ 6 * r ^ 2 * s ^ 2 := by nlinarith
        have h4 : r ≤ 4 * r * s ^ 3 := by nlinarith [Nat.pow_le_pow_right hs (by decide : 1 ≤ 3)]
        calc
          (r + s * r) ^ 2 + r = r ^ 2 + 2 * r ^ 2 * s + r ^ 2 * s ^ 2 + r := by ring
          _ ≤ r ^ 4 + 4 * r ^ 3 * s + 6 * r ^ 2 * s ^ 2 + 4 * r * s ^ 3 + s ^ 4 := by omega
          _ = (r + s) ^ (2 ^ 2) := by ring
      | succ k =>
        set m := k + 2
        have hm : 2 ≤ m := by omega
        have ihm : rackoffBound r s m ≤ (r + s) ^ (m ^ m) := ih (by omega)
        have hbase : 2 ≤ r + s := by omega
        have h1 : r + s * rackoffBound r s m ≤ (r + s) ^ (1 + m ^ m) := by
          have hpow1 : 1 ≤ (r + s) ^ (m ^ m) := Nat.one_le_pow _ _ (by omega)
          calc
            r + s * rackoffBound r s m
                ≤ r + s * (r + s) ^ (m ^ m) := Nat.add_le_add_left (Nat.mul_le_mul_left s ihm) r
            _ ≤ r * (r + s) ^ (m ^ m) + s * (r + s) ^ (m ^ m) :=
              Nat.add_le_add_right (Nat.le_mul_of_pos_right r hpow1) _
            _ = (r + s) * (r + s) ^ (m ^ m) := by ring
            _ = (r + s) ^ (m ^ m + 1) := (pow_succ' (r + s) (m ^ m)).symm
            _ = (r + s) ^ (1 + m ^ m) := by rw [add_comm (m ^ m) 1]
        have h2 : (r + s * rackoffBound r s m) ^ (m + 1) ≤ (r + s) ^ ((m + 1) * (1 + m ^ m)) := by
          calc
            (r + s * rackoffBound r s m) ^ (m + 1)
                ≤ ((r + s) ^ (1 + m ^ m)) ^ (m + 1) := Nat.pow_le_pow_left h1 _
            _ = (r + s) ^ ((1 + m ^ m) * (m + 1)) := (pow_mul _ _ _).symm
            _ = (r + s) ^ ((m + 1) * (1 + m ^ m)) := by rw [mul_comm]
        have h3 : (r + s) ^ (m ^ m) ≤ (r + s) ^ ((m + 1) * (1 + m ^ m)) := by
          apply Nat.pow_le_pow_right (by omega)
          exact le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (by omega))
        have hexp : 1 + (m + 1) * (1 + m ^ m) ≤ (m + 1) ^ (m + 1) := by
          have hbin := succ_pow_ge_two_mul_pow_add_one hm
          have hmul := Nat.mul_le_mul_left (m + 1) hbin
          have hpos : 1 ≤ (m + 1) * m ^ m := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega))
          calc
            1 + (m + 1) * (1 + m ^ m) = 1 + (m + 1) + (m + 1) * m ^ m := by ring
            _ ≤ (m + 1) + 2 * ((m + 1) * m ^ m) := by omega
            _ = (m + 1) * (2 * m ^ m + 1) := by ring
            _ ≤ (m + 1) * (m + 1) ^ m := hmul
            _ = (m + 1) ^ (m + 1) := (pow_succ' (m + 1) m).symm
        calc
          rackoffBound r s (m + 1)
              = (r + s * rackoffBound r s m) ^ (m + 1) + rackoffBound r s m := rfl
          _ ≤ (r + s) ^ ((m + 1) * (1 + m ^ m)) + (r + s) ^ (m ^ m) :=
            Nat.add_le_add h2 ihm
          _ ≤ (r + s) ^ ((m + 1) * (1 + m ^ m)) + (r + s) ^ ((m + 1) * (1 + m ^ m)) :=
            Nat.add_le_add_left h3 _
          _ = 2 * (r + s) ^ ((m + 1) * (1 + m ^ m)) := by ring
          _ ≤ (r + s) * (r + s) ^ ((m + 1) * (1 + m ^ m)) := Nat.mul_le_mul_right _ hbase
          _ = (r + s) ^ ((m + 1) * (1 + m ^ m) + 1) := (pow_succ' _ _).symm
          _ = (r + s) ^ (1 + (m + 1) * (1 + m ^ m)) := by rw [add_comm ((m + 1) * (1 + m ^ m)) 1]
          _ ≤ (r + s) ^ ((m + 1) ^ (m + 1)) := Nat.pow_le_pow_right (by omega) hexp

/-- First-exit decomposition for `ReachWord` relative to a box `X`: either the entire run stays in
`X`, or the start is outside `X`, or there is a first step exiting `X`. -/
theorem ReachWord.in_or_first_exit {P : Type u} (X : Set (P → ℕ))
    {σ : List (Transition P)} {α β : P → ℕ} (h : ReachWord σ α β) :
    ReachWordIn X σ α β ∨ α ∉ X ∨
      ∃ (u : List (Transition P)) (t : Transition P) (v : List (Transition P))
        (μ γ : P → ℕ),
        σ = u ++ t :: v ∧ ReachWordIn X u α μ ∧ Step t μ γ ∧ γ ∉ X ∧ ReachWord v γ β := by
  induction σ generalizing α with
  | nil =>
    rw [reachWord_nil_iff] at h
    subst h
    by_cases hα : α ∈ X
    · exact Or.inl (ReachWordIn.nil hα)
    · exact Or.inr (Or.inl hα)
  | cons t σ ih =>
    rw [reachWord_cons_iff] at h
    rcases h with ⟨γ, hstep, hrest⟩
    by_cases hα : α ∈ X
    · rcases ih hrest with hin | hγout | ⟨u, t', v, μ, δ, rfl, hu, hs, hδout, hv⟩
      · exact Or.inl (ReachWordIn.cons hα hstep hin)
      · exact Or.inr (Or.inr ⟨[], t, σ, α, γ, rfl, ReachWordIn.nil hα, hstep, hγout, hrest⟩)
      · exact Or.inr (Or.inr
          ⟨t :: u, t', v, μ, δ, rfl, ReachWordIn.cons hα hstep hu, hs, hδout, hv⟩)
    · exact Or.inr (Or.inl hα)

/-- Lifting a transition word in `T|_Q` back to a word in `T` of the same length. -/
theorem exists_lift_word_restrict {P : Type u} {T : PetriNet P} {Q : Set P}
    {σQ : List (Transition Q)} (hσQ : ∀ t ∈ σQ, t ∈ (T.restrict Q).transitions) :
    ∃ σ : List (Transition P), (∀ t ∈ σ, t ∈ T.transitions) ∧
      σ.map (Transition.restrict Q) = σQ ∧ σ.length = σQ.length := by
  induction σQ with
  | nil => exact ⟨[], by simp, rfl, rfl⟩
  | cons t σQ ih =>
    rcases PetriNet.mem_restrict_iff.mp (hσQ t (List.mem_cons_self ..)) with ⟨t₀, ht₀, rfl⟩
    rcases ih (fun t' ht' ↦ hσQ t' (List.mem_cons_of_mem _ ht')) with ⟨σ, hσ, hmap, hlen⟩
    refine ⟨t₀ :: σ, ?_, by simp [hmap], by simp [hlen]⟩
    intro t' ht'
    rcases List.mem_cons.mp ht' with rfl | htail
    · exact ht₀
    · exact hσ t' htail

/-- Cardinality of the bounded box `{γ : Q → ℕ | ∀ q, γ q < b}` equals `b ^ |Q|`. -/
private theorem ncard_box_eq {Q : Type u} [Fintype Q] (b : ℕ) :
    ({γ : Q → ℕ | ∀ q : Q, γ q < b}).Finite ∧
    ({γ : Q → ℕ | ∀ q : Q, γ q < b}).ncard = b ^ Fintype.card Q := by
  classical
  let X : Set (Q → ℕ) := {γ | ∀ q, γ q < b}
  let enc : (Q → Fin b) → (Q → ℕ) := fun f q ↦ (f q).1
  have himg : enc '' (Set.univ : Set (Q → Fin b)) = X := by
    ext γ
    constructor
    · rintro ⟨f, _, rfl⟩ q
      exact (f q).2
    · intro hγ
      exact ⟨fun q ↦ ⟨γ q, hγ q⟩, Set.mem_univ _, rfl⟩
  have hfin : X.Finite := himg ▸ (Set.toFinite _).image enc
  refine ⟨hfin, ?_⟩
  have hinj : Function.Injective enc := by
    intro f₁ f₂ heq
    funext q
    exact Fin.ext (congr_fun heq q)
  change X.ncard = b ^ Fintype.card Q
  rw [← himg, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card]
  simp

/-- Transport a restricted `ReachWord` from `Q` to a subset `Q' = Q \ {x}` along `eQ : Q' ≃ S`. -/
private theorem reachWord_restrict_sub {P : Type u} {Q : Set P} {x : Q}
    (τ : List (Transition P)) (a c : Q → ℕ)
    (h : ReachWord (τ.map (Transition.restrict Q)) a c) :
    ReachWord (τ.map (Transition.restrict (Q \ {x.1})))
      (fun q' : (Q \ {x.1} : Set P) ↦ a ⟨q'.1, q'.2.1⟩)
      (fun q' : (Q \ {x.1} : Set P) ↦ c ⟨q'.1, q'.2.1⟩) := by
  induction τ generalizing a with
  | nil =>
    rw [List.map_nil, reachWord_nil_iff] at h ⊢
    funext q'; exact congr_fun h _
  | cons t τ ih =>
    rw [List.map_cons, reachWord_cons_iff] at h ⊢
    rcases h with ⟨m, hstep, hr⟩
    rcases step_iff.mp hstep with ⟨δ, ha, hm⟩
    refine ⟨fun q' ↦ m ⟨q'.1, q'.2.1⟩, step_iff.mpr ⟨fun q' ↦ δ ⟨q'.1, q'.2.1⟩, ?_, ?_⟩, ih m hr⟩
    · funext q'
      have := congr_fun ha ⟨q'.1, q'.2.1⟩
      simpa [Transition.restrict_src, restrictConfig_apply] using this
    · funext q'
      have := congr_fun hm ⟨q'.1, q'.2.1⟩
      simpa [Transition.restrict_tgt, restrictConfig_apply] using this

/-- Transport a restricted `ReachWord` from `Q \ {x}` to `S = {q : Q | q ≠ x}`. -/
private theorem reachWord_sub_to_compl {P : Type u} {Q : Set P} {x : Q}
    (τ : List (Transition P)) (a c : (Q \ {x.1} : Set P) → ℕ)
    (h : ReachWord (τ.map (Transition.restrict (Q \ {x.1}))) a c) :
    ReachWord ((τ.map (Transition.restrict Q)).map (Transition.restrict {q : Q | q ≠ x}))
      (fun q : ({q : Q | q ≠ x} : Set Q) ↦ a ⟨q.1.1, q.1.2, fun heq ↦ q.2 (Subtype.ext heq)⟩)
      (fun q : ({q : Q | q ≠ x} : Set Q) ↦ c ⟨q.1.1, q.1.2, fun heq ↦ q.2 (Subtype.ext heq)⟩) := by
  induction τ generalizing a with
  | nil =>
    simp only [List.map_nil, reachWord_nil_iff] at h ⊢
    funext q; exact congr_fun h _
  | cons t τ ih =>
    simp only [List.map_cons, reachWord_cons_iff] at h ⊢
    rcases h with ⟨m, hstep, hr⟩
    rcases step_iff.mp hstep with ⟨δ, ha, hm⟩
    refine ⟨fun q ↦ m ⟨q.1.1, q.1.2, fun heq ↦ q.2 (Subtype.ext heq)⟩,
      step_iff.mpr ⟨fun q ↦ δ ⟨q.1.1, q.1.2, fun heq ↦ q.2 (Subtype.ext heq)⟩, ?_, ?_⟩, ih m hr⟩
    · funext q
      have := congr_fun ha ⟨q.1.1, q.1.2, fun heq ↦ q.2 (Subtype.ext heq)⟩
      simpa [Transition.restrict_src, restrictConfig_apply] using this
    · funext q
      have := congr_fun hm ⟨q.1.1, q.1.2, fun heq ↦ q.2 (Subtype.ext heq)⟩
      simpa [Transition.restrict_tgt, restrictConfig_apply] using this

/-- Inductive step of Rackoff's coverability lemma when a configuration `γ` has a large coordinate
`γ x ≥ r + s · λ_d`. -/
private theorem rackoff_step_of_large_coord {P : Type u} [Fintype P] {T : PetriNet P} {ρ : P → ℕ}
    {d : ℕ} {Q : Set P} [Fintype Q] (hcard : Fintype.card Q = d + 1)
    (ih : ∀ (Q' : Set P) [Fintype Q'], Fintype.card Q' = d →
      ∀ (α' : Q' → ℕ), (T.restrict Q').Coverable α' (restrictConfig Q' ρ) →
      ∃ (w : List (Transition P)) (β' : Q' → ℕ),
        (∀ t ∈ w, t ∈ T.transitions) ∧
        w.length ≤ rackoffBound (configInfNorm ρ) T.infNorm d ∧
        ReachWord (w.map (Transition.restrict Q')) α' β' ∧ restrictConfig Q' ρ ≤ β')
    {γ β : Q → ℕ} {v : List (Transition P)} (hvmem : ∀ t ∈ v, t ∈ T.transitions)
    (hvreach : ReachWord (v.map (Transition.restrict Q)) γ β) (hβle : restrictConfig Q ρ ≤ β)
    {x : Q} (hbx : configInfNorm ρ + T.infNorm * rackoffBound (configInfNorm ρ) T.infNorm d ≤ γ x) :
    ∃ (w : List (Transition P)) (β_new : Q → ℕ),
      (∀ t ∈ w, t ∈ T.transitions) ∧
      w.length ≤ rackoffBound (configInfNorm ρ) T.infNorm d ∧
      ReachWord (w.map (Transition.restrict Q)) γ β_new ∧ restrictConfig Q ρ ≤ β_new := by
  classical
  let Q' : Set P := Q \ {x.1}
  have hequiv : Option Q' ≃ Q :=
    { toFun := fun o ↦ match o with | none => x | some q' => ⟨q'.1, q'.2.1⟩
      invFun := fun q ↦ if h : q = x then none
        else some ⟨q.1, q.2, fun heq ↦ h (Subtype.ext heq)⟩
      left_inv := fun o ↦ by
        cases o with
        | none => simp
        | some q' =>
          have hne : (⟨q'.1, q'.2.1⟩ : Q) ≠ x := fun h ↦ q'.2.2 (congr_arg Subtype.val h)
          simp [hne]
      right_inv := fun q ↦ by
        by_cases h : q = x <;> simp [h] }
  have hcard' : Fintype.card Q' = d := by
    have h1 := Fintype.card_congr hequiv
    rw [Fintype.card_option, hcard] at h1
    omega
  have hcov' :
      (T.restrict Q').Coverable (fun q' : Q' ↦ γ ⟨q'.1, q'.2.1⟩) (restrictConfig Q' ρ) := by
    rw [PetriNet.coverable_iff]
    refine ⟨fun q' : Q' ↦ β ⟨q'.1, q'.2.1⟩, ?_, fun q' ↦ ?_⟩
    · rw [PetriNet.reachable_iff]
      refine ⟨v.map (Transition.restrict Q'), ?_, reachWord_restrict_sub v γ β hvreach⟩
      intro t ht
      rcases List.mem_map.mp ht with ⟨t₀, ht₀, rfl⟩
      exact PetriNet.mem_restrict_iff.mpr ⟨t₀, hvmem t₀ ht₀, rfl⟩
    · have := hβle ⟨q'.1, q'.2.1⟩
      simpa [restrictConfig_apply] using this
  rcases ih Q' hcard' (fun q' ↦ γ ⟨q'.1, q'.2.1⟩) hcov' with ⟨w, β', hwmem, hwlen, hwreach, hβ'le⟩
  let S : Set Q := {q : Q | q ≠ x}
  have hwS_raw := reachWord_sub_to_compl (x := x) w (fun q' ↦ γ ⟨q'.1, q'.2.1⟩) β' hwreach
  have hγeq : (fun q : S ↦ γ ⟨q.1.1, q.1.2⟩) = restrictConfig S γ := by
    funext q; simp [restrictConfig_apply]
  have hwS : ReachWord ((w.map (Transition.restrict Q)).map (Transition.restrict S))
      (restrictConfig S γ)
      (fun q : S ↦ β' ⟨q.1.1, q.1.2, fun heq ↦ q.2 (Subtype.ext heq)⟩) := by
    rwa [hγeq] at hwS_raw
  have hlarge_x : ∀ q : Q, q ∉ S →
      (w.map (Transition.restrict Q)).length * (T.restrict Q).infNorm ≤ γ q := by
    intro q hq
    have hqx : q = x := by
      by_contra hne
      exact hq hne
    rw [hqx, List.length_map]
    have hnorm : (T.restrict Q).infNorm ≤ T.infNorm := T.restrict_infNorm_le Q
    calc
      w.length * (T.restrict Q).infNorm
          ≤ rackoffBound (configInfNorm ρ) T.infNorm d * T.infNorm := Nat.mul_le_mul hwlen hnorm
      _ = T.infNorm * rackoffBound (configInfNorm ρ) T.infNorm d := mul_comm _ _
      _ ≤ configInfNorm ρ + T.infNorm * rackoffBound (configInfNorm ρ) T.infNorm d :=
        Nat.le_add_left _ _
      _ ≤ γ x := hbx
  have hwQmem : ∀ t ∈ w.map (Transition.restrict Q), t ∈ (T.restrict Q).transitions := by
    intro t ht
    rcases List.mem_map.mp ht with ⟨t₀, ht₀, rfl⟩
    exact PetriNet.mem_restrict_iff.mpr ⟨t₀, hwmem t₀ ht₀, rfl⟩
  rcases reachWord_lift_of_large hwQmem hwS hlarge_x with ⟨β_new, hw_new, hβS, hβx⟩
  refine ⟨w, β_new, hwmem, hwlen, hw_new, ?_⟩
  intro q
  by_cases hqx : q = x
  · rw [hqx]
    have hlow := hβx x (fun hx ↦ hx rfl)
    rw [List.length_map] at hlow
    have hnorm : (T.restrict Q).infNorm ≤ T.infNorm := T.restrict_infNorm_le Q
    have hprod : w.length * (T.restrict Q).infNorm ≤
        T.infNorm * rackoffBound (configInfNorm ρ) T.infNorm d := by
      rw [mul_comm]
      exact Nat.mul_le_mul hnorm hwlen
    have hρx : restrictConfig Q ρ x ≤ configInfNorm ρ := by
      rw [restrictConfig_apply]
      exact le_configInfNorm ρ x.1
    have hsub : configInfNorm ρ ≤ γ x - w.length * (T.restrict Q).infNorm :=
      Nat.le_sub_of_add_le (le_trans (Nat.add_le_add_left hprod _) hbx)
    exact le_trans hρx (le_trans hsub hlow)
  · have hqS : q ∈ S := hqx
    have h1 : β_new q = β' ⟨q.1, q.2, fun heq ↦ hqS (Subtype.ext heq)⟩ := by
      have := congr_fun hβS ⟨q, hqS⟩
      simpa [restrictConfig_apply] using this
    rw [h1]
    have h2 := hβ'le ⟨q.1, q.2, fun heq ↦ hqS (Subtype.ext heq)⟩
    simpa [restrictConfig_apply] using h2

/-- Core Rackoff induction on `d = |Q|` (Appendix A, `main.tex:591-600`). -/
private theorem rackoff_ind {P : Type u} [Fintype P] (T : PetriNet P) (ρ : P → ℕ) :
    ∀ (d : ℕ) (Q : Set P) [Fintype Q], Fintype.card Q = d →
    ∀ (α : Q → ℕ), (T.restrict Q).Coverable α (restrictConfig Q ρ) →
    ∃ (σ : List (Transition P)) (β : Q → ℕ),
      (∀ t ∈ σ, t ∈ T.transitions) ∧
      σ.length ≤ rackoffBound (configInfNorm ρ) T.infNorm d ∧
      ReachWord (σ.map (Transition.restrict Q)) α β ∧ restrictConfig Q ρ ≤ β := by
  classical
  intro d
  induction d with
  | zero =>
    intro Q _ hcard α _
    have hEmpty : IsEmpty Q := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨[], α, by simp, Nat.zero_le _, ReachWord.refl α, fun q ↦ hEmpty.elim q⟩
  | succ d ih =>
    intro Q _ hcard α hcov
    rcases PetriNet.coverable_iff.mp hcov with ⟨β, hreach0, hβle⟩
    rcases PetriNet.reachable_iff.mp hreach0 with ⟨σQ, hσQ, hreachQ⟩
    rcases exists_lift_word_restrict hσQ with ⟨σ, hσmem, hmap, _⟩
    have hreach : ReachWord (σ.map (Transition.restrict Q)) α β := hmap.symm ▸ hreachQ
    let b := configInfNorm ρ + T.infNorm * rackoffBound (configInfNorm ρ) T.infNorm d
    let Box : Set (Q → ℕ) := {γ | ∀ q : Q, γ q < b}
    rcases ncard_box_eq (Q := Q) b with ⟨hBox_fin, hBox_card⟩
    rw [hcard] at hBox_card
    rcases hreach.in_or_first_exit Box with
      hin | hαout | ⟨uQ, tQ, vQ, μ, γ, hmap_eq, huQ, htQ, hγout, hvQ⟩
    · -- Case 1: entire run stays inside `Box`.
      rcases hin.exists_short hBox_fin with ⟨σQ', hlen', hsub', hin'⟩
      have hσQ'_mem : ∀ t ∈ σQ', t ∈ (T.restrict Q).transitions := by
        intro t ht
        rcases List.mem_map.mp (hsub' t ht) with ⟨t₀, ht₀, rfl⟩
        exact PetriNet.mem_restrict_iff.mpr ⟨t₀, hσmem t₀ ht₀, rfl⟩
      rcases exists_lift_word_restrict hσQ'_mem with ⟨σ', hσ'mem, hσ'map, hσ'len⟩
      refine ⟨σ', β, hσ'mem, ?_, hσ'map.symm ▸ hin'.toReachWord, hβle⟩
      rw [hσ'len]
      have hle_b : σQ'.length ≤ b ^ (d + 1) := by omega
      exact le_trans hle_b (Nat.le_add_right _ _)
    · -- Case 2a: starting configuration `α` already has some coordinate `α x ≥ b`.
      have hαx : ∃ x : Q, b ≤ α x := by
        by_contra hall
        push Not at hall
        exact hαout hall
      rcases hαx with ⟨x, hbx⟩
      rcases rackoff_step_of_large_coord hcard ih hσmem hreach hβle hbx with
        ⟨w, β_new, hwmem, hwlen, hwreach, hble⟩
      exact ⟨w, β_new, hwmem, le_trans hwlen (Nat.le_add_left _ _), hwreach, hble⟩
    · -- Case 2b: `uQ` stays in `Box`, `tQ` enters `γ ∉ Box`, then `vQ` covers `ρ|_Q`.
      rcases huQ.exists_short hBox_fin with ⟨uQ', huQ'len, huQ'sub, huQ'in⟩
      have huQ'mem : ∀ t ∈ uQ', t ∈ (T.restrict Q).transitions := by
        intro t ht
        have hmem2 : t ∈ σ.map (Transition.restrict Q) := by
          rw [hmap_eq]; exact List.mem_append_left _ (huQ'sub t ht)
        rcases List.mem_map.mp hmem2 with ⟨t₀, ht₀, rfl⟩
        exact PetriNet.mem_restrict_iff.mpr ⟨t₀, hσmem t₀ ht₀, rfl⟩
      have htQmem : tQ ∈ (T.restrict Q).transitions := by
        have hmem : tQ ∈ σ.map (Transition.restrict Q) := by
          rw [hmap_eq]; exact List.mem_append_right _ (List.mem_cons_self ..)
        rcases List.mem_map.mp hmem with ⟨t₀, ht₀, rfl⟩
        exact PetriNet.mem_restrict_iff.mpr ⟨t₀, hσmem t₀ ht₀, rfl⟩
      have hvQmem : ∀ t ∈ vQ, t ∈ (T.restrict Q).transitions := by
        intro t ht
        have hmem : t ∈ σ.map (Transition.restrict Q) := by
          rw [hmap_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ ht)
        rcases List.mem_map.mp hmem with ⟨t₁, ht₁, rfl⟩
        exact PetriNet.mem_restrict_iff.mpr ⟨t₁, hσmem t₁ ht₁, rfl⟩
      rcases exists_lift_word_restrict huQ'mem with ⟨u, humem, humap, hulen⟩
      rcases PetriNet.mem_restrict_iff.mp htQmem with ⟨t₀, ht₀mem, rfl⟩
      rcases exists_lift_word_restrict hvQmem with ⟨v, hvmem, hvmap, _⟩
      have hγx : ∃ x : Q, b ≤ γ x := by
        by_contra hall
        push Not at hall
        exact hγout hall
      rcases hγx with ⟨x, hbx⟩
      rcases rackoff_step_of_large_coord hcard ih hvmem (hvmap.symm ▸ hvQ) hβle hbx with
        ⟨w, β_new, hwmem, hwlen, hwreach, hble⟩
      refine ⟨u ++ t₀ :: w, β_new, ?_, ?_, ?_, hble⟩
      · intro t ht
        rcases List.mem_append.mp ht with htu | httw
        · exact humem t htu
        · rcases List.mem_cons.mp httw with rfl | htw
          · exact ht₀mem
          · exact hwmem t htw
      · simp only [List.length_append, List.length_cons]
        rw [hulen]
        have hu1 : uQ'.length + 1 ≤ b ^ (d + 1) := by omega
        calc
          uQ'.length + (w.length + 1) = (uQ'.length + 1) + w.length := by omega
          _ ≤ b ^ (d + 1) + rackoffBound (configInfNorm ρ) T.infNorm d :=
            Nat.add_le_add hu1 hwlen
      · rw [List.map_append, List.map_cons, humap]
        exact huQ'in.toReachWord.comp (reachWord_cons_iff.mpr ⟨γ, htQ, hwreach⟩)

/-- Lemma `lem:rackoff` (`main.tex:266-271`, Rackoff 1978): if `ρ` is `T`-coverable from `α`,
then there exists a word `σ ∈ T*` of length at most `(‖ρ‖_∞ + ‖T‖_∞)^{|P|^{|P|}}` and a
configuration `β` such that `α →^σ β ≥ ρ`. -/
theorem exists_short_cover_word {P : Type u} [Fintype P] {T : PetriNet P} {α ρ : P → ℕ}
    (hcov : T.Coverable α ρ) :
    ∃ (σ : List (Transition P)) (β : P → ℕ),
      (∀ t ∈ σ, t ∈ T.transitions) ∧
      σ.length ≤ (configInfNorm ρ + T.infNorm) ^ (Fintype.card P ^ Fintype.card P) ∧
      ReachWord σ α β ∧ ρ ≤ β := by
  by_cases hd : Fintype.card P = 0
  · have hEmpty : IsEmpty P := Fintype.card_eq_zero_iff.mp hd
    exact ⟨[], α, by simp, Nat.zero_le _, ReachWord.refl α, fun p ↦ hEmpty.elim p⟩
  by_cases hr : configInfNorm ρ = 0
  · have hρ0 : ρ = 0 := by
      funext p
      have hp := le_configInfNorm ρ p
      change ρ p = 0
      omega
    subst hρ0
    exact ⟨[], α, by simp, Nat.zero_le _, ReachWord.refl α, fun _ ↦ Nat.zero_le _⟩
  by_cases hs : T.infNorm = 0
  · rcases PetriNet.coverable_iff.mp hcov with ⟨β, hreach0, hle⟩
    rcases PetriNet.reachable_iff.mp hreach0 with ⟨σ, hσ, hreach⟩
    have hαβ : α = β := by
      funext p
      have h1 := hreach.apply_le_add_length_mul_infNorm hσ p
      have h2 := hreach.sub_length_mul_infNorm_le hσ p
      rw [hs, mul_zero, add_zero] at h1
      rw [hs, mul_zero, Nat.sub_zero] at h2
      omega
    subst hαβ
    exact ⟨[], α, by simp, Nat.zero_le _, ReachWord.refl α, hle⟩
  have hcovU : (T.restrict Set.univ).Coverable (restrictConfig Set.univ α)
      (restrictConfig Set.univ ρ) := by
    rw [PetriNet.coverable_iff]
    rcases PetriNet.coverable_iff.mp hcov with ⟨β, hreach, hle⟩
    exact ⟨restrictConfig Set.univ β, T.reachable_restrict Set.univ hreach,
      restrictConfig_mono Set.univ hle⟩
  have hcardU : Fintype.card (Set.univ : Set P) = Fintype.card P :=
    Fintype.card_congr (Equiv.Set.univ P)
  rcases rackoff_ind T ρ (Fintype.card P) Set.univ hcardU (restrictConfig Set.univ α) hcovU with
    ⟨σ, βU, hσmem, hσlen, hreachU, hleU⟩
  let β : P → ℕ := fun p ↦ βU ⟨p, Set.mem_univ p⟩
  have hreachP : ReachWord σ α β := by
    have hback : ∀ (τ : List (Transition P)) (a : P → ℕ) (c : ↥(Set.univ : Set P) → ℕ),
        ReachWord (τ.map (Transition.restrict Set.univ)) (restrictConfig Set.univ a) c →
        ReachWord τ a (fun p ↦ c ⟨p, Set.mem_univ p⟩) := by
      intro τ
      induction τ with
      | nil =>
        intro a c h
        rw [List.map_nil, reachWord_nil_iff] at h
        rw [reachWord_nil_iff]
        funext p
        have := congr_fun h ⟨p, Set.mem_univ p⟩
        simpa [restrictConfig_apply] using this
      | cons t τ ihτ =>
        intro a c h
        rw [List.map_cons, reachWord_cons_iff] at h
        rcases h with ⟨m, hstep, hr⟩
        rcases step_iff.mp hstep with ⟨δ, ha, hm⟩
        rw [reachWord_cons_iff]
        refine ⟨fun p ↦ m ⟨p, Set.mem_univ p⟩,
          step_iff.mpr ⟨fun p ↦ δ ⟨p, Set.mem_univ p⟩, ?_, ?_⟩, ?_⟩
        · funext p
          have := congr_fun ha ⟨p, Set.mem_univ p⟩
          simpa [Transition.restrict_src, restrictConfig_apply] using this
        · funext p
          have := congr_fun hm ⟨p, Set.mem_univ p⟩
          simpa [Transition.restrict_tgt, restrictConfig_apply] using this
        · have hm' : restrictConfig Set.univ (fun p ↦ m ⟨p, Set.mem_univ p⟩) = m := by
            funext q; simp [restrictConfig_apply]
          exact ihτ (fun p ↦ m ⟨p, Set.mem_univ p⟩) c (hm'.symm ▸ hr)
    exact hback σ α βU hreachU
  refine ⟨σ, β, hσmem, le_trans hσlen (rackoffBound_le (by omega) (by omega) (by omega)),
    hreachP, fun p ↦ ?_⟩
  have := hleU ⟨p, Set.mem_univ p⟩
  simpa [β, restrictConfig_apply] using this

/-! ### Lemma `lem:basis` (`main.tex:275-280`) -/

/-- Lemma `lem:basis` (`main.tex:275-280`): if `ρ` is `(T, F)`-stabilized, `h > 0` satisfies
`h ≥ ‖T‖_∞ · (1 + ‖T‖_∞)^{|P|^{|P|}}`, and `R = {p ∈ P | ρ(p) < h}`, then every configuration `α`
with `α|_R ≤ ρ|_R` is `(T, F)`-stabilized. -/
theorem isStabilized_of_restrict_le {P : Type u} [Fintype P] {T : PetriNet P} {F : Set P}
    {ρ : P → ℕ} (hρ : T.IsStabilized F ρ)
    {h : ℕ} (hh_pos : 0 < h)
    (hh : T.infNorm * (1 + T.infNorm) ^ (Fintype.card P ^ Fintype.card P) ≤ h)
    {α : P → ℕ}
    (hle : restrictConfig {p : P | ρ p < h} α ≤ restrictConfig {p : P | ρ p < h} ρ) :
    T.IsStabilized F α := by
  rw [PetriNet.isStabilized_iff] at hρ ⊢
  let R : Set P := {p : P | ρ p < h}
  let μ : R → ℕ := fun r ↦ restrictConfig R ρ r - restrictConfig R α r
  have hρR : restrictConfig R ρ = restrictConfig R α + μ := by
    funext r
    have hr : restrictConfig R α r ≤ restrictConfig R ρ r := hle r
    dsimp [μ]
    omega
  intro β hαβ p hpF
  by_contra hne
  have hβp : 0 < β p := Nat.pos_of_ne_zero hne
  have hρp : ρ p = 0 := hρ ρ (T.reachable_refl ρ) p hpF
  have hpR : p ∈ R := by
    change ρ p < h
    omega
  have hcov : T.Coverable α (singleConfig p) :=
    PetriNet.coverable_iff.mpr ⟨β, hαβ, singleConfig_le_iff.mpr hβp⟩
  rcases exists_short_cover_word hcov with ⟨σ, η, hσmem, hσlen, hαη, hηge⟩
  rw [configInfNorm_singleConfig] at hσlen
  have hrunR : ReachWord (σ.map (Transition.restrict R)) (restrictConfig R ρ)
      (restrictConfig R η + μ) := by
    rw [hρR]
    exact (hαη.restrict R).add_right μ
  have hlarge : ∀ q : P, q ∉ R → σ.length * T.infNorm ≤ ρ q := by
    intro q hqR
    have hqge : h ≤ ρ q := by
      change ¬ ρ q < h at hqR
      omega
    calc
      σ.length * T.infNorm
          ≤ (1 + T.infNorm) ^ (Fintype.card P ^ Fintype.card P) * T.infNorm :=
        Nat.mul_le_mul_right _ hσlen
      _ = T.infNorm * (1 + T.infNorm) ^ (Fintype.card P ^ Fintype.card P) := mul_comm _ _
      _ ≤ h := hh
      _ ≤ ρ q := hqge
  rcases reachWord_lift_of_large hσmem hrunR hlarge with ⟨δ, hρδ, hδR, _⟩
  have hδp_eq : δ p = η p + μ ⟨p, hpR⟩ := by
    have := congr_fun hδR ⟨p, hpR⟩
    simpa [restrictConfig_apply] using this
  have hηp : 0 < η p := singleConfig_le_iff.mp hηge
  have hδp_zero : δ p = 0 := hρ δ (PetriNet.reachable_iff.mpr ⟨σ, hσmem, hρδ⟩) p hpF
  omega

end Papers.arxiv_2109_15171
