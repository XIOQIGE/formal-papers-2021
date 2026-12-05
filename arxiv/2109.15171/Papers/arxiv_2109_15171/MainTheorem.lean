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

public import Papers.arxiv_2109_15171.BottomConfig
public import Papers.arxiv_2109_15171.MulticycleReduction
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main State Complexity Lower Bound (`thm:main`)

This module formalizes Section 8 (`sec:main`, `main.tex:438-556`) and Theorem 1 (`thm:main`,
`main.tex:219-222`) of Jérôme Leroux, *"State Complexity of Protocols With Leaders"*
(`arXiv:2109.15171`).

## Main results

* `state_complexity_lower_bound` (`thm:main`, `main.tex:219-222`): every protocol with finite
  interaction-width stably computing the counting predicate `φ_{i ≥ n}` satisfies
  `n ≤ (4 + 4 · width(→*) + 2 · |ρ_L|)^{|P|^{(|P|+2)^2}}`.
-/

public section

namespace Papers.arxiv_2109_15171

universe u

/-! ### Arithmetic Estimates for Section 8 (`main.tex:457-464, 552`) -/

/-- For `d ≥ 2`, `d^d ≤ (d - 1)^(d - 1) * (1 + (2 + (d - 1)^(d - 1))^d)`. -/
private theorem main_exp_ge_pow_self {d : ℕ} (hd : 2 ≤ d) :
    d ^ d ≤ (d - 1) ^ (d - 1) * (1 + (2 + (d - 1) ^ (d - 1)) ^ d) := by
  have hd1 : 1 ≤ d - 1 := by omega
  have hp : 1 ≤ (d - 1) ^ (d - 1) := Nat.one_le_pow _ _ hd1
  have hdle : d ≤ 2 + (d - 1) ^ (d - 1) := by
    by_cases h2 : d = 2
    · subst h2; decide
    · have hself : d - 1 ≤ (d - 1) ^ (d - 1) := le_self_pow₀ hd1 (by omega)
      omega
  have h1 : d ^ d ≤ (2 + (d - 1) ^ (d - 1)) ^ d := Nat.pow_le_pow_left hdle d
  calc
    d ^ d ≤ (2 + (d - 1) ^ (d - 1)) ^ d := h1
    _ ≤ 1 + (2 + (d - 1) ^ (d - 1)) ^ d := Nat.le_add_left _ 1
    _ = 1 * (1 + (2 + (d - 1) ^ (d - 1)) ^ d) := (one_mul _).symm
    _ ≤ (d - 1) ^ (d - 1) * (1 + (2 + (d - 1) ^ (d - 1)) ^ d) :=
      Nat.mul_le_mul_right _ hp

/-- For `d ≥ 2`, `d ^ d = d * d ^ (d - 1)`. -/
private theorem pow_self_eq_mul_pred {d : ℕ} (hd : 1 ≤ d) :
    d ^ d = d * d ^ (d - 1) := by
  calc
    d ^ d = d ^ ((d - 1) + 1) := by rw [Nat.sub_add_cancel hd]
    _ = d * d ^ (d - 1) := pow_succ' d (d - 1)

/-- For `d ≥ 2`, the exponent `r = 2 (d - 1)^{d - 1} (1 + (2 + (d - 1)^{d - 1})^d) (5d^2 + 2d + 4)`
is bounded by `d^{(d + 2)^2}` (`main.tex:552`). -/
private theorem main_exponent_le {d : ℕ} (hd : 2 ≤ d) :
    2 * ((d - 1) ^ (d - 1) * (1 + (2 + (d - 1) ^ (d - 1)) ^ d)) * (5 * d ^ 2 + 2 * d + 4) ≤
      d ^ ((d + 2) ^ 2) := by
  have h1 : 2 * (d - 1) ^ (d - 1) ≤ d ^ d := by
    have hpow : (d - 1) ^ (d - 1) ≤ d ^ (d - 1) := Nat.pow_le_pow_left (by omega) _
    rw [pow_self_eq_mul_pred (d := d) (by omega)]
    exact Nat.mul_le_mul hd hpow
  have h2 : 1 + (2 + (d - 1) ^ (d - 1)) ^ d ≤ d ^ (d ^ 2) := by
    by_cases h2d : d = 2
    · subst h2d; decide
    · have hge3 : 3 ≤ d := by omega
      have hge4 : 4 ≤ (d - 1) ^ (d - 1) := by
        have hbase : 2 ≤ d - 1 := by omega
        calc
          4 = 2 ^ 2 := by decide
          _ ≤ (d - 1) ^ 2 := Nat.pow_le_pow_left hbase 2
          _ ≤ (d - 1) ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h3mul : 3 * (d - 1) ^ (d - 1) ≤ d ^ d := by
        have hpow : (d - 1) ^ (d - 1) ≤ d ^ (d - 1) := Nat.pow_le_pow_left (by omega) _
        rw [pow_self_eq_mul_pred (d := d) (by omega)]
        exact Nat.mul_le_mul hge3 hpow
      have hlt : 2 + (d - 1) ^ (d - 1) < d ^ d := by omega
      have hpow_lt : (2 + (d - 1) ^ (d - 1)) ^ d < (d ^ d) ^ d :=
        Nat.pow_lt_pow_left hlt (by omega)
      have hsq : (d ^ d) ^ d = d ^ (d ^ 2) := by rw [← pow_mul, sq]
      rw [hsq] at hpow_lt
      omega
  have h3 : 5 * d ^ 2 + 2 * d + 4 ≤ d ^ 5 := by
    by_cases h2d : d = 2
    · subst h2d; decide
    · have hge3 : 3 ≤ d := by omega
      have h2d_le : 2 * d ≤ d ^ 2 := by nlinarith
      have h4_le : 4 ≤ d ^ 2 := by nlinarith
      have h7_le : 7 ≤ d ^ 3 := by
        calc
          7 ≤ 3 ^ 3 := by decide
          _ ≤ d ^ 3 := Nat.pow_le_pow_left hge3 3
      calc
        5 * d ^ 2 + 2 * d + 4 ≤ 7 * d ^ 2 := by omega
        _ ≤ d ^ 3 * d ^ 2 := Nat.mul_le_mul_right _ h7_le
        _ = d ^ 5 := by rw [← pow_add]
  have hexp : d + d ^ 2 + 5 ≤ (d + 2) ^ 2 := by nlinarith
  calc
    2 * ((d - 1) ^ (d - 1) * (1 + (2 + (d - 1) ^ (d - 1)) ^ d)) * (5 * d ^ 2 + 2 * d + 4)
        = (2 * (d - 1) ^ (d - 1)) * (1 + (2 + (d - 1) ^ (d - 1)) ^ d) *
            (5 * d ^ 2 + 2 * d + 4) := by ring
    _ ≤ d ^ d * d ^ (d ^ 2) * d ^ 5 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    _ = d ^ (d + d ^ 2 + 5) := by rw [← pow_add, ← pow_add]
    _ ≤ d ^ ((d + 2) ^ 2) := Nat.pow_le_pow_right (by omega) hexp

/-- For every `d : ℕ`, `d ≤ 2 ^ d`. -/
private theorem nat_le_two_pow (d : ℕ) : d ≤ 2 ^ d := by
  induction d with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
    rw [pow_succ]
    omega

/-- Monotonicity of `extractBound` in the norm parameters. -/
private theorem extractBound_mono {d t₁ t₂ r₁ r₂ : ℕ} (ht : t₁ ≤ t₂) (hr : r₁ ≤ r₂) :
    extractBound d t₁ r₁ ≤ extractBound d t₂ r₂ := by
  rw [extractBound_eq, extractBound_eq]
  exact Nat.pow_le_pow_left (by omega) _

/-! ### List, Initial Configuration, and Control-State Net Helpers -/

/-- Extending `k • singleConfig ⟨i, hi⟩` from `I` to `P` equals `k • singleConfig i`. -/
private theorem extendConfig_smul_singleConfig {P : Type u} {I : Set P} {i : P} (hi : i ∈ I)
    (k : ℕ) :
    extendConfig I (k • singleConfig (⟨i, hi⟩ : I)) = k • singleConfig i := by
  funext p
  by_cases hp : p ∈ I
  · rw [extendConfig_of_mem _ hp]
    simp only [Pi.smul_apply, nsmul_eq_mul]
    by_cases hpi : p = i
    · subst hpi; simp
    · have hne : (⟨p, hp⟩ : I) ≠ ⟨i, hi⟩ := fun h ↦ hpi (congr_arg Subtype.val h)
      simp [singleConfig_ne hpi, singleConfig_ne hne]
  · rw [extendConfig_of_not_mem _ hp]
    have hpi : p ≠ i := fun h ↦ hp (h ▸ hi)
    simp [singleConfig_ne hpi]

/-- Total length of `(List.replicate n w).flatten` is `n * w.length`. -/
private theorem length_flatten_replicate {α : Type*} (n : ℕ) (w : List α) :
    (List.replicate n w).flatten.length = n * w.length := by
  simp [List.length_flatten]

/-- Every element of `(List.replicate n w).flatten` belongs to `w`. -/
private theorem mem_flatten_replicate {α : Type*} {n : ℕ} {w : List α} {x : α}
    (hx : x ∈ (List.replicate n w).flatten) : x ∈ w := by
  rcases List.mem_flatten.mp hx with ⟨l, hl, hxl⟩
  rwa [List.eq_of_mem_replicate hl] at hxl

/-- Mapping `f` over `(List.replicate n w).flatten` commutes with `replicate` and `flatten`. -/
private theorem map_flatten_replicate {α β : Type*} (f : α → β) (n : ℕ) (w : List α) :
    ((List.replicate n w).flatten).map f = (List.replicate n (w.map f)).flatten := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.map_append, ih]

/-- Parikh count of `List.replicate n θ` is `n * parikh θ e`. -/
private theorem multicycleParikh_replicate {P : Type u} {S : Type*}
    (n : ℕ) (θ : List (S × Transition P × S)) (e : S × Transition P × S) :
    multicycleParikh (List.replicate n θ) e = n * parikh θ e := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, multicycleParikh_cons, ih, Nat.add_mul, one_mul, Nat.add_comm]

/-- Displacement of `List.replicate n θ` is `n * pathDisp θ p`. -/
private theorem multicycleDisp_replicate {P : Type u} {S : Type*}
    (n : ℕ) (θ : List (S × Transition P × S)) (p : P) :
    multicycleDisp (List.replicate n θ) p = (n : ℤ) * pathDisp θ p := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, multicycleDisp_cons, ih]
    push_cast
    ring

/-- Displacement of `(List.replicate n w).flatten` is `n * wordDisp w p`. -/
private theorem wordDisp_flatten_replicate {P : Type u} (n : ℕ) (w : List (Transition P)) (p : P) :
    wordDisp (List.replicate n w).flatten p = (n : ℤ) * wordDisp w p := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, wordDisp_append, ih]
    push_cast
    ring

/-! ### Edge Cases of Theorem 1 (`T.infNorm = 0` and `|P| ≤ 1`) -/

/-- Edge case 1: any Petri net representing a protocol stably computing `φ_{i ≥ n}` with `n ≥ 2`
must have positive infinity norm `T.infNorm > 0`. -/
private theorem infNorm_pos_of_counting {P : Type u} [Fintype P]
    {T : PetriNet P} {F : Set P} {ρL : P → ℕ} {i : P} {n : ℕ} (hn2 : 2 ≤ n)
    (hreach_zero : ∀ m < n, ∀ γ : P → ℕ,
      T.Reachable (ρL + m • singleConfig i) γ →
      ∃ μ : P → ℕ, T.Reachable γ μ ∧ T.IsStabilized F μ)
    (hnot_zero_of_ge : ∀ m : ℕ, n ≤ m → ∀ μ : P → ℕ,
      T.Reachable (ρL + m • singleConfig i) μ → ¬ T.IsStabilized F μ) :
    0 < T.infNorm := by
  by_contra hT0
  have hT0' : T.infNorm = 0 := by omega
  have hreach_eq : ∀ α β : P → ℕ, T.Reachable α β → α = β := by
    intro α β h
    rcases PetriNet.reachable_iff.mp h with ⟨σ, hσ, hrun⟩
    funext p
    have h1 := hrun.apply_le_add_length_mul_infNorm hσ p
    have h2 := hrun.sub_length_mul_infNorm_le hσ p
    simp only [hT0', mul_zero, add_zero, Nat.sub_zero] at h1 h2
    omega
  rcases hreach_zero 1 (by omega) (ρL + 1 • singleConfig i) (T.reachable_refl _) with
    ⟨μ, hμeq, hμstab⟩
  have hμ1 : ρL + 1 • singleConfig i = μ := hreach_eq _ _ hμeq
  subst hμ1
  have hstabN : T.IsStabilized F (ρL + n • singleConfig i) := by
    rw [PetriNet.isStabilized_iff]
    intro β hβ p hpF
    have hβeq : ρL + n • singleConfig i = β := hreach_eq _ _ hβ
    rw [← hβeq]
    have h1zero := (PetriNet.isStabilized_iff.mp hμstab) _ (T.reachable_refl _) p hpF
    simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul] at h1zero ⊢
    by_cases hpi : p = i
    · subst hpi; simp at h1zero
    · simpa [singleConfig_ne hpi] using h1zero
  exact hnot_zero_of_ge n le_rfl _ (T.reachable_refl _) hstabN

/-- Edge case 2 (`main.tex:456`): any protocol stably computing `φ_{i ≥ n}` with `n ≥ 2` must have
at least `2` states. -/
private theorem card_ge_two_of_counting {P : Type u} [Fintype P]
    (prot : Protocol P) {T : PetriNet P} (hT_eq : T.Reachable = prot.rel)
    {i : P} (hi : i ∈ prot.initial) {n : ℕ} (hn2 : 2 ≤ n)
    (hcomp : prot.StablyComputes (countingPredicate prot.initial i hi n))
    (hreach_zero : ∀ m < n, ∀ γ : P → ℕ,
      T.Reachable (prot.leader + m • singleConfig i) γ →
      ∃ μ : P → ℕ, T.Reachable γ μ ∧ T.IsStabilized (prot.output ⁻¹' {Output.zero}) μ)
    (hnot_zero_of_ge : ∀ m : ℕ, n ≤ m → ∀ μ : P → ℕ,
      T.Reachable (prot.leader + m • singleConfig i) μ →
      ¬ T.IsStabilized (prot.output ⁻¹' {Output.zero}) μ) :
    2 ≤ Fintype.card P := by
  by_contra hd1
  have hall_eq : ∀ p : P, p = i := by
    intro p
    have hsub : Subsingleton P := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact Subsingleton.elim p i
  let ρn : prot.initial → ℕ := n • singleConfig ⟨i, hi⟩
  have hpred_n : countingPredicate prot.initial i hi n ρn = true := by
    rw [countingPredicate_eq_true_iff]; simp [ρn]
  rcases (Protocol.stablyComputes_iff.mp hcomp) ρn _ (prot.rel_refl _) with ⟨δ, _, hδone⟩
  rw [hpred_n, isOutputStable_true_iff] at hδone
  have hδout : configOutput prot.output δ = {Output.one} :=
    (isOneStable_iff.mp hδone) δ (prot.rel_refl δ)
  have hmem1 : Output.one ∈ configOutput prot.output δ := by rw [hδout]; simp
  rcases mem_configOutput_iff.mp hmem1 with ⟨p₀, _, hp₀⟩
  have hout_i : prot.output i = Output.one := by rw [← hall_eq p₀]; exact hp₀
  have hstab_zero : ∀ μ : P → ℕ, T.IsStabilized (prot.output ⁻¹' {Output.zero}) μ → μ = 0 := by
    intro μ hμ
    funext p
    rw [hall_eq p]
    have hiF : i ∉ prot.output ⁻¹' {Output.zero} := by simp [hout_i]
    exact (PetriNet.isStabilized_iff.mp hμ) μ (T.reachable_refl μ) i hiF
  have hadd := isAdditive_iff.mp T.reachable_isAdditive
  rcases hreach_zero 0 (by omega) prot.leader (by simpa using T.reachable_refl prot.leader) with
    ⟨μ₀, hL0, hμ₀stab⟩
  have hμ₀0 : μ₀ = 0 := hstab_zero μ₀ hμ₀stab
  rw [hμ₀0] at hL0 hμ₀stab
  have hL1_to_i : T.Reachable (prot.leader + 1 • singleConfig i) (singleConfig i) := by
    have h1 := hadd prot.leader 0 (singleConfig i) hL0
    rw [one_nsmul]
    simpa using h1
  rcases hreach_zero 1 (by omega) (singleConfig i) hL1_to_i with ⟨μ₁, hi0, hμ₁stab⟩
  rw [hstab_zero μ₁ hμ₁stab] at hi0
  have hm0 : ∀ m : ℕ, T.Reachable (m • singleConfig i) 0 := by
    intro m
    induction m with
    | zero => simpa using T.reachable_refl 0
    | succ k ih =>
      have hstep : T.Reachable (singleConfig i + k • singleConfig i) (0 + k • singleConfig i) :=
        hadd (singleConfig i) 0 (k • singleConfig i) hi0
      rw [zero_add] at hstep
      have heq : (k + 1) • singleConfig i = singleConfig i + k • singleConfig i := by
        rw [add_nsmul, one_nsmul, add_comm]
      rw [heq]
      exact T.reachable_trans hstep ih
  have hLn0 : T.Reachable (prot.leader + n • singleConfig i) 0 :=
    T.reachable_trans (by simpa using hadd prot.leader 0 (n • singleConfig i) hL0) (hm0 n)
  have _ := hT_eq
  exact hnot_zero_of_ge n le_rfl 0 hLn0 hμ₀stab

/-! ### Control-State Net Construction on a Bottom Component (`main.tex:484-488`) -/

/-- Strong connectivity, edge count bound, and path/run correspondence for the control-state
Petri net built on the bottom component `S = Comp_{(T|_{P'})|_{Q_sub}}(α|_{Q_sub})`. -/
private theorem controlStateNet_of_bottom {P : Type u}
    (T : PetriNet P) (P' : Set P) (Q_sub : Set P') (α : P' → ℕ)
    (hα_bot : ((T.restrict P').restrict Q_sub).IsBottom (restrictConfig Q_sub α)) :
    let T' := T.restrict P'
    let s₀_val : Q_sub → ℕ := restrictConfig Q_sub α
    let S_set : Set (Q_sub → ℕ) := (T'.restrict Q_sub).component s₀_val
    let tQ : Transition P → Transition Q_sub := fun t ↦ (t.restrict P').restrict Q_sub
    let toQ : (P → ℕ) → (Q_sub → ℕ) := fun γ ↦ restrictConfig Q_sub (restrictConfig P' γ)
    let G : ControlStatePetriNet P S_set :=
      { net := T
        edges := {e : S_set × Transition P × S_set |
          e.2.1 ∈ T.transitions ∧ Step (tQ e.2.1) e.1.1 e.2.2.1}
        edges_subset := fun _ he ↦ he.1 }
    S_set.Finite ∧
    G.IsStronglyConnected ∧
    (∀ [Fintype S_set], G.edges.ncard ≤ Fintype.card S_set * T.transitions.ncard) ∧
    (∀ {x y : S_set} {π : List (S_set × Transition P × S_set)},
      G.IsPath x π y → ReachWord ((pathLabel π).map tQ) x.1 y.1) ∧
    (∀ (τ : List (Transition P)) (γ₁ γ₂ : P → ℕ) (h1 : toQ γ₁ ∈ S_set),
      (∀ t ∈ τ, t ∈ T.transitions) → ReachWord τ γ₁ γ₂ →
      ∃ (h2 : toQ γ₂ ∈ S_set) (π : List (S_set × Transition P × S_set)),
        G.IsPath ⟨toQ γ₁, h1⟩ π ⟨toQ γ₂, h2⟩ ∧ pathLabel π = τ) := by
  classical
  intro T' s₀_val S_set tQ toQ G
  have hS_fin : S_set.Finite := (PetriNet.isBottom_iff.mp hα_bot).1
  refine ⟨hS_fin, ?_, ?_, ?_, ?_⟩
  · -- Strong connectivity.
    rw [G.isStronglyConnected_iff]
    intro s₁ s₂
    have h12 : (T'.restrict Q_sub).Reachable s₁.1 s₂.1 :=
      (T'.restrict Q_sub).reachable_trans (PetriNet.mem_component_iff.mp s₁.2).2
        (PetriNet.mem_component_iff.mp s₂.2).1
    rcases PetriNet.reachable_iff.mp h12 with ⟨τQ, hτQ_mem, hτQ_run⟩
    rcases exists_lift_word_restrict hτQ_mem with ⟨τ', hτ'_mem, hτ'_map, _⟩
    rcases exists_lift_word_restrict hτ'_mem with ⟨τ, hτ_mem, hτ_map, _⟩
    have hτ_mapQ : τ.map tQ = τQ := by rw [← hτ'_map, ← hτ_map, List.map_map]; rfl
    rw [← hτ_mapQ] at hτQ_run
    have hbuild : ∀ (l : List (Transition P)) (x : S_set),
        (∀ t ∈ l, t ∈ T.transitions) → ReachWord (l.map tQ) x.1 s₂.1 →
        ∃ π : List (S_set × Transition P × S_set), G.IsPath x π s₂ := by
      intro l
      induction l with
      | nil =>
        intro x _ hr
        rw [List.map_nil, reachWord_nil_iff] at hr
        have hx : x = s₂ := Subtype.ext hr
        subst hx
        exact ⟨[], ControlStatePetriNet.IsPath.refl G x⟩
      | cons t l ihl =>
        intro x hl hr
        rw [List.map_cons, reachWord_cons_iff] at hr
        rcases hr with ⟨m, hstep, hrest⟩
        have htT : t ∈ T.transitions := hl t (List.mem_cons_self ..)
        have htQ_mem : tQ t ∈ (T'.restrict Q_sub).transitions :=
          PetriNet.mem_restrict_iff.mpr ⟨t.restrict P',
            PetriNet.mem_restrict_iff.mpr ⟨t, htT, rfl⟩, rfl⟩
        have hm_reach : (T'.restrict Q_sub).Reachable s₀_val m :=
          (T'.restrict Q_sub).reachable_trans (PetriNet.mem_component_iff.mp x.2).1
            (PetriNet.reachable_iff.mpr ⟨[tQ t], by simp [htQ_mem], ReachWord.single hstep⟩)
        have hm_mem : m ∈ S_set :=
          PetriNet.mem_component_iff.mpr ⟨hm_reach, (PetriNet.isBottom_iff.mp hα_bot).2 m hm_reach⟩
        let xm : S_set := ⟨m, hm_mem⟩
        rcases ihl xm (fun t' ht' ↦ hl t' (List.mem_cons_of_mem _ ht')) hrest with ⟨π, hπ⟩
        exact ⟨(x, t, xm) :: π, G.isPath_cons_iff.mpr ⟨⟨htT, hstep⟩, rfl, hπ⟩⟩
    exact hbuild τ s₁ hτ_mem hτQ_run
  · -- Edge count bound `|E| ≤ |S| * |T|`.
    intro _
    let proj : S_set × Transition P × S_set → S_set × Transition P := fun e ↦ (e.1, e.2.1)
    have hinj : Set.InjOn proj G.edges := by
      intro e₁ he₁ e₂ he₂ heq
      have h1 : e₁.1 = e₂.1 := congr_arg (fun x : S_set × Transition P ↦ x.1) heq
      have h2 : e₁.2.1 = e₂.2.1 := congr_arg (fun x : S_set × Transition P ↦ x.2) heq
      have h3 : e₁.2.2 = e₂.2.2 := Subtype.ext (he₁.2.unique (h1 ▸ h2 ▸ he₂.2))
      exact Prod.ext h1 (Prod.ext h2 h3)
    have himg : proj '' G.edges ⊆ (Set.univ : Set S_set) ×ˢ T.transitions := by
      rintro _ ⟨e, he, rfl⟩
      exact ⟨Set.mem_univ _, he.1⟩
    have hfin_prod : ((Set.univ : Set S_set) ×ˢ T.transitions).Finite :=
      (Set.toFinite _).prod T.finite
    have hcard_img : (proj '' G.edges).ncard = G.edges.ncard := by
      rw [Set.ncard_eq_toFinset_card _ (G.edges_finite.image proj),
        Set.ncard_eq_toFinset_card _ G.edges_finite]
      have htoF : (G.edges_finite.image proj).toFinset = G.edges_finite.toFinset.image proj := by
        ext x; simp [Set.Finite.mem_toFinset]
      rw [htoF]
      exact Finset.card_image_of_injOn fun x hx y hy hxy ↦
        hinj (G.edges_finite.mem_toFinset.mp hx) (G.edges_finite.mem_toFinset.mp hy) hxy
    calc
      G.edges.ncard = (proj '' G.edges).ncard := hcard_img.symm
      _ ≤ ((Set.univ : Set S_set) ×ˢ T.transitions).ncard := Set.ncard_le_ncard himg hfin_prod
      _ = (Set.univ : Set S_set).ncard * T.transitions.ncard := Set.ncard_prod ..
      _ = Fintype.card S_set * T.transitions.ncard := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  · -- Path to restricted `ReachWord`.
    intro x y π hπ
    induction π generalizing x with
    | nil =>
      rw [G.isPath_nil_iff] at hπ
      subst hπ
      rw [pathLabel_nil, List.map_nil]
      exact ReachWord.refl x.1
    | cons e π ih =>
      rw [G.isPath_cons_iff] at hπ
      rw [pathLabel_cons, List.map_cons, reachWord_cons_iff]
      refine ⟨e.2.2.1, hπ.2.1 ▸ hπ.1.2, ih hπ.2.2⟩
  · -- `ReachWord` to path in `G`.
    intro τ
    induction τ with
    | nil =>
      intro γ₁ γ₂ h1 _ hr
      rw [reachWord_nil_iff] at hr
      subst hr
      exact ⟨h1, [], ControlStatePetriNet.IsPath.refl G _, pathLabel_nil⟩
    | cons t τ ih =>
      intro γ₁ γ₂ h1 hτ hr
      rw [reachWord_cons_iff] at hr
      rcases hr with ⟨γm, hstep, hrest⟩
      have htT : t ∈ T.transitions := hτ t (List.mem_cons_self ..)
      have hstepQ : Step (tQ t) (toQ γ₁) (toQ γm) := (hstep.restrict P').restrict Q_sub
      have htQ_mem : tQ t ∈ (T'.restrict Q_sub).transitions :=
        PetriNet.mem_restrict_iff.mpr ⟨t.restrict P',
          PetriNet.mem_restrict_iff.mpr ⟨t, htT, rfl⟩, rfl⟩
      have hm_reach : (T'.restrict Q_sub).Reachable s₀_val (toQ γm) :=
        (T'.restrict Q_sub).reachable_trans (PetriNet.mem_component_iff.mp h1).1
          (PetriNet.reachable_iff.mpr ⟨[tQ t], by simp [htQ_mem], ReachWord.single hstepQ⟩)
      have hm_mem : toQ γm ∈ S_set :=
        PetriNet.mem_component_iff.mpr ⟨hm_reach, (PetriNet.isBottom_iff.mp hα_bot).2 _ hm_reach⟩
      rcases ih γm γ₂ hm_mem (fun t' ht' ↦ hτ t' (List.mem_cons_of_mem _ ht')) hrest with
        ⟨h2, π, hπ, hlab⟩
      refine ⟨h2, (⟨toQ γ₁, h1⟩, t, ⟨toQ γm, hm_mem⟩) :: π,
        G.isPath_cons_iff.mpr ⟨⟨htT, hstepQ⟩, rfl, hπ⟩, by simp [hlab]⟩

/-! ### Core Contradiction Step (`main.tex:507-549`) -/

/-- Given the multicycle `Θ` and elementary path `π` with `Δ(Θ) + Δ(π) = μ - α'` and `#Θ(e) ≥ ℓ`,
applying `lem:basis`, `lem:multi`, `lem:euler`, and `lem:large` yields a contradiction whenever
`n > h^{2d + 4} * ℓ` (`main.tex:507-549`). -/
private theorem main_contradiction_step {P : Type u} [Fintype P]
    {T : PetriNet P} {F : Set P} {ρL : P → ℕ} {i : P} {n : ℕ}
    (hd2 : 2 ≤ Fintype.card P) (hTpos : 0 < T.infNorm)
    (hnot_zero_of_ge : ∀ m : ℕ, n ≤ m → ∀ μ : P → ℕ,
      T.Reachable (ρL + m • singleConfig i) μ → ¬ T.IsStabilized F μ)
    {b : ℕ} (hb_ge4 : 4 ≤ b)
    (hbasis_exp : T.infNorm * (1 + T.infNorm) ^ (Fintype.card P ^ Fintype.card P) ≤
      Fintype.card P * (1 + T.infNorm) * b)
    {P' : Set P} [Fintype P'] (hP'_def : P' = {p : P | p ≠ i})
    {Q_sub : Set P'} {α η : P' → ℕ}
    (hα_norm : (Fintype.card P - 1) * configInfNorm α ≤ b)
    (hη_Q : restrictConfig Q_sub η = restrictConfig Q_sub α)
    {S_set : Set (Q_sub → ℕ)} [Fintype S_set] [Nonempty S_set]
    (hS_card : Fintype.card S_set ≤ b)
    {G : ControlStatePetriNet P S_set} (hG_net : G.net = T) (hG_sc : G.IsStronglyConnected)
    (hE_le : G.edges.ncard ≤ (Fintype.card P * (1 + T.infNorm) * b) ^ (2 * Fintype.card P + 1))
    {s₀ : S_set} (hs₀_val : s₀.1 = restrictConfig Q_sub α)
    (hpath_to_reachQ : ∀ {x y : S_set} {π : List (S_set × Transition P × S_set)},
      G.IsPath x π y →
      ReachWord ((pathLabel π).map fun t ↦ (t.restrict P').restrict Q_sub) x.1 y.1)
    {σ wPow σEPow σ' : List (Transition P)}
    (hσ_mem : ∀ t ∈ σ, t ∈ T.transitions) (hwPow_mem : ∀ t ∈ wPow, t ∈ T.transitions)
    (hσEPow_mem : ∀ t ∈ σEPow, t ∈ T.transitions) (hσ'_mem : ∀ t ∈ σ', t ∈ T.transitions)
    (hσ_len : σ.length ≤ b)
    (hwPow_len : wPow.length ≤
      (Fintype.card P * (1 + T.infNorm) * b) ^ (2 * Fintype.card P + 3) *
      (Fintype.card P * (1 + T.infNorm) * b) ^ (5 * Fintype.card P ^ 2) * b)
    {α' η' δ' μ : P → ℕ}
    (hα'_run : ReachWord σ (ρL + (n - 1) • singleConfig i) α')
    (hη'_run : ReachWord wPow α' η')
    (hδ'_run : ReachWord σEPow η' δ')
    (hσ'_run : ReachWord σ' δ' μ)
    (hα'_P' : restrictConfig P' α' = α)
    (hη'_P' : restrictConfig P' η' = η)
    (hη_large : ∀ p : P', p ∉ Q_sub →
      (Fintype.card P * (1 + T.infNorm) * b) ^ (5 * Fintype.card P ^ 2) ≤ η p)
    (hμ_stab : T.IsStabilized F μ)
    {Θ : List (List (S_set × Transition P × S_set))}
    {π : List (S_set × Transition P × S_set)}
    (hΘ_mc : G.IsMulticycle Θ)
    (hΘ_par_ge : ∀ e ∈ G.edges,
      (Fintype.card P * (1 + T.infNorm) * b) ^ (5 * Fintype.card P ^ 2) ≤ multicycleParikh Θ e)
    (hΘ_disp_eq : ∀ p : P, multicycleDisp Θ p + pathDisp π p = (μ p : ℤ) - (α' p : ℤ))
    (hπ_L1 : actionL1Norm (pathDisp π) ≤ Fintype.card P * b * T.infNorm)
    (hgt : (Fintype.card P * (1 + T.infNorm) * b) ^ (2 * Fintype.card P + 4) *
      (Fintype.card P * (1 + T.infNorm) * b) ^ (5 * Fintype.card P ^ 2) < n) :
    False := by
  classical
  set d := Fintype.card P
  set h := d * (1 + T.infNorm) * b
  set k := d * h ^ (d ^ 2 + d + 1)
  set a := h ^ (2 * d + 3)
  set ℓ := h ^ (5 * d ^ 2)
  have hh_ge16 : 16 ≤ h := by
    have h1 : 2 ≤ 1 + T.infNorm := by omega
    calc
      16 = 2 * 2 * 4 := by decide
      _ ≤ d * (1 + T.infNorm) * b := Nat.mul_le_mul (Nat.mul_le_mul hd2 h1) hb_ge4
  have hT_le_h : T.infNorm ≤ h := by
    have h1 : 1 + T.infNorm ≤ d * (1 + T.infNorm) * b :=
      le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < d))
        (Nat.le_mul_of_pos_right _ (by omega : 0 < b))
    omega
  have hd_le_h : d ≤ h :=
    le_trans (Nat.le_mul_of_pos_right d (by omega : 0 < 1 + T.infNorm))
      (Nat.le_mul_of_pos_right _ (by omega : 0 < b))
  have hadd := isAdditive_iff.mp T.reachable_isAdditive
  let ρ' : P → ℕ := ρL + (n - 1) • singleConfig i
  have hρ'_i : n - 1 ≤ ρ' i := by simp [ρ']
  have hα'_low_i : ρ' i - σ.length * T.infNorm ≤ α' i := hα'_run.sub_length_mul_infNorm_le hσ_mem i
  have hη'_low_i : α' i - wPow.length * T.infNorm ≤ η' i :=
    hη'_run.sub_length_mul_infNorm_le hwPow_mem i
  -- Step 1: Apply `lem:basis` on `R = {p | μ p < h}` and deduce `i ∈ R`.
  let R : Set P := {p : P | μ p < h}
  have hstab_R : ∀ μ' : P → ℕ, restrictConfig R μ' ≤ restrictConfig R μ → T.IsStabilized F μ' :=
    fun _ hle ↦ isStabilized_of_restrict_le hμ_stab (by omega) hbasis_exp hle
  have hi_R : i ∈ R := by
    by_contra hi_notR
    have hμi_R : restrictConfig R (μ + singleConfig i) ≤ restrictConfig R μ := by
      intro r
      have hri : r.1 ≠ i := fun hEq ↦ hi_notR (hEq ▸ r.2)
      simp [restrictConfig_apply, singleConfig_ne hri]
    have hμi_stab : T.IsStabilized F (μ + singleConfig i) := hstab_R _ hμi_R
    have hρ'_to_μ : T.Reachable ρ' μ :=
      PetriNet.reachable_iff.mpr ⟨((σ ++ wPow) ++ σEPow) ++ σ',
        fun t ht ↦ by
          rcases List.mem_append.mp ht with h123 | h4
          · rcases List.mem_append.mp h123 with h12 | h3
            · exact (List.mem_append.mp h12).elim (hσ_mem t) (hwPow_mem t)
            · exact hσEPow_mem t h3
          · exact hσ'_mem t h4,
        ((hα'_run.comp hη'_run).comp hδ'_run).comp hσ'_run⟩
    have hreach_n : T.Reachable (ρL + n • singleConfig i) (μ + singleConfig i) := by
      have h1 := hadd ρ' μ (singleConfig i) hρ'_to_μ
      have h2 : ρ' + singleConfig i = ρL + n • singleConfig i := by
        funext p
        simp only [ρ', Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
        have hn1' : n - 1 + 1 = n := by omega
        calc
          ρL p + (n - 1) * singleConfig i p + singleConfig i p
              = ρL p + (n - 1 + 1) * singleConfig i p := by ring
          _ = ρL p + n * singleConfig i p := by rw [hn1']
      rwa [h2] at h1
    exact hnot_zero_of_ge n le_rfl _ hreach_n hμi_stab
  -- Step 2: Apply `lem:multi` on `R' = R \ {i}`.
  let R' : Set P := {p : P | p ∈ R ∧ p ≠ i}
  have hΔ_R'_L1 : actionL1Norm (restrictAction R' (multicycleDisp Θ)) ≤ d * h := by
    rw [actionL1Norm_eq_sum]
    have hR'_card : Fintype.card R' ≤ d - 1 := by
      have hsub : R' ⊆ P' := by rw [hP'_def]; exact fun p hp ↦ hp.2
      have hcardP' : P'.ncard = d - 1 := by
        have hcomp : P' = ({i} : Set P)ᶜ := by rw [hP'_def]; ext p; simp
        rw [hcomp]
        have h1 := Set.ncard_compl_add_ncard ({i} : Set P)
        rw [Set.ncard_singleton, Nat.card_eq_fintype_card] at h1
        omega
      have h1 : Fintype.card R' = R'.ncard := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      rw [h1, ← hcardP']
      exact Set.ncard_le_ncard hsub (Set.toFinite P')
    have hterm : ∀ r : R', (restrictAction R' (multicycleDisp Θ) r).natAbs ≤
        μ r.1 + α' r.1 + (pathDisp π r.1).natAbs := by
      intro r
      rw [restrictAction_apply]
      have heq := hΘ_disp_eq r.1
      have h1 : multicycleDisp Θ r.1 = (μ r.1 : ℤ) - (α' r.1 : ℤ) - pathDisp π r.1 := by linarith
      rw [h1]
      omega
    have hsum_μ : ∑ r : R', μ r.1 ≤ (d - 1) * h := by
      calc
        ∑ r : R', μ r.1 ≤ ∑ _r : R', h := Finset.sum_le_sum fun r _ ↦ Nat.le_of_lt r.2.1
        _ = Fintype.card R' * h := by simp
        _ ≤ (d - 1) * h := Nat.mul_le_mul_right h hR'_card
    have hsum_α : ∑ r : R', α' r.1 ≤ b := by
      have hαr : ∀ r : R', α' r.1 ≤ configInfNorm α := by
        intro r
        have hrP' : r.1 ∈ P' := by rw [hP'_def]; exact r.2.2
        have h1 : α' r.1 = α ⟨r.1, hrP'⟩ := by
          have := congr_fun hα'_P' ⟨r.1, hrP'⟩
          simpa [restrictConfig_apply] using this
        rw [h1]
        exact le_configInfNorm α ⟨r.1, hrP'⟩
      calc
        ∑ r : R', α' r.1 ≤ ∑ _r : R', configInfNorm α := Finset.sum_le_sum fun r _ ↦ hαr r
        _ = Fintype.card R' * configInfNorm α := by simp
        _ ≤ (d - 1) * configInfNorm α := Nat.mul_le_mul_right _ hR'_card
        _ ≤ b := hα_norm
    have hsum_π : ∑ r : R', (pathDisp π r.1).natAbs ≤ d * b * T.infNorm := by
      have hsub : ∑ r : R', (pathDisp π r.1).natAbs ≤ ∑ p : P, (pathDisp π p).natAbs := by
        rw [← Finset.sum_image (f := fun p ↦ (pathDisp π p).natAbs)
          (g := Subtype.val) (fun _ _ _ _ hEq ↦ Subtype.ext hEq)]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      rw [actionL1Norm_eq_sum] at hπ_L1
      exact le_trans hsub hπ_L1
    have hsum_le : ∑ r : R', (restrictAction R' (multicycleDisp Θ) r).natAbs ≤
        (∑ r : R', μ r.1) + (∑ r : R', α' r.1) + ∑ r : R', (pathDisp π r.1).natAbs := by
      calc
        ∑ r : R', (restrictAction R' (multicycleDisp Θ) r).natAbs
            ≤ ∑ r : R', (μ r.1 + α' r.1 + (pathDisp π r.1).natAbs) :=
          Finset.sum_le_sum fun r _ ↦ hterm r
        _ = (∑ r : R', μ r.1) + (∑ r : R', α' r.1) + ∑ r : R', (pathDisp π r.1).natAbs := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hdb_h : d * b * T.infNorm + d * b = h := by dsimp [h]; ring
    have hd1_h : (d - 1) * h + h = d * h := by
      have : (d - 1) + 1 = d := by omega
      calc
        (d - 1) * h + h = ((d - 1) + 1) * h := by ring
        _ = d * h := by rw [this]
    have hb_le_db : b ≤ d * b := Nat.le_mul_of_pos_left b (by omega)
    omega
  have h12ST_lt_h : 1 + 2 * Fintype.card S_set * T.infNorm < h := by
    have h1 : 2 * Fintype.card S_set * T.infNorm ≤ 2 * b * T.infNorm :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hS_card)
    have h2 : 2 * b + 2 * b * T.infNorm ≤ h := by
      calc
        2 * b + 2 * b * T.infNorm = 2 * (1 + T.infNorm) * b := by ring
        _ ≤ d * (1 + T.infNorm) * b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd2)
    omega
  have hk_cond : actionL1Norm (restrictAction R' (multicycleDisp Θ)) *
      (1 + 2 * Fintype.card S_set * G.net.infNorm) ^ (d * (d + 1)) < k := by
    rw [hG_net]
    have hpow_lt : (1 + 2 * Fintype.card S_set * T.infNorm) ^ (d * (d + 1)) < h ^ (d * (d + 1)) :=
      Nat.pow_lt_pow_left h12ST_lt_h (by positivity)
    have hk_eq : k = (d * h) * h ^ (d * (d + 1)) := by
      dsimp [k]
      rw [mul_assoc, ← pow_succ']
      congr 2
      ring
    rw [hk_eq]
    by_cases h0 : actionL1Norm (restrictAction R' (multicycleDisp Θ)) = 0
    · rw [h0, zero_mul]
      exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.one_le_pow _ _ (by omega))
    · calc
        actionL1Norm (restrictAction R' (multicycleDisp Θ)) *
            (1 + 2 * Fintype.card S_set * T.infNorm) ^ (d * (d + 1))
            < actionL1Norm (restrictAction R' (multicycleDisp Θ)) * h ^ (d * (d + 1)) :=
          Nat.mul_lt_mul_of_pos_left hpow_lt (Nat.pos_of_ne_zero h0)
        _ ≤ (d * h) * h ^ (d * (d + 1)) := Nat.mul_le_mul_right _ hΔ_R'_L1
  rcases multicycle_reduction G (hG_net ▸ hTpos) hΘ_mc R' hk_cond with
    ⟨Θ', hΘ'_mc, _hΘ'_le0, hΘ'_lt0, hΘ'_ge0, _hΘ'_gt0, hΘ'_R', hΘ'_par, hΘ'_len⟩
  -- Step 3: Show `m = -Δ(Θ')(i) > 0` and construct `η_cfg = m·i + Δ(Θ')`.
  have hΔi_le : multicycleDisp Θ i ≤ -(k : ℤ) := by
    have hμi : μ i < h := hi_R
    have hσ_norm_le : σ.length * T.infNorm ≤ h := by
      calc
        σ.length * T.infNorm ≤ b * T.infNorm := Nat.mul_le_mul_right _ hσ_len
        _ ≤ d * (1 + T.infNorm) * b := by
          have h1 : b * T.infNorm ≤ (1 + T.infNorm) * b := by
            rw [mul_comm b T.infNorm]
            exact Nat.mul_le_mul_right b (by omega)
          have h2 : (1 + T.infNorm) * b ≤ d * (1 + T.infNorm) * b := by
            rw [mul_assoc]
            exact Nat.le_mul_of_pos_left _ (by omega)
          exact le_trans h1 h2
    have hπi : (pathDisp π i).natAbs ≤ h := by
      have h1 : (pathDisp π i).natAbs ≤ actionL1Norm (pathDisp π) := by
        rw [actionL1Norm_eq_sum]
        exact Finset.single_le_sum (f := fun p ↦ (pathDisp π p).natAbs)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have h2 : d * b * T.infNorm ≤ h := by
        have hEq : h = d * b + d * b * T.infNorm := by dsimp [h]; ring
        omega
      omega
    have h3hk : 3 * h + k ≤ h ^ (2 * d + 4) * ℓ := by
      have h3h : 3 * h ≤ h ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_right h (by omega)
      have hk_le : k ≤ h ^ (d ^ 2 + d + 2) := by
        dsimp [k]
        calc
          d * h ^ (d ^ 2 + d + 1) ≤ h * h ^ (d ^ 2 + d + 1) := Nat.mul_le_mul_right _ hd_le_h
          _ = h ^ (d ^ 2 + d + 2) := (pow_succ' _ _).symm
      have hexp_le : d ^ 2 + d + 3 ≤ 5 * d ^ 2 + 2 * d + 4 := by nlinarith only [hd2]
      have h2_le : 2 ≤ d ^ 2 + d + 2 := by nlinarith only [hd2]
      calc
        3 * h + k ≤ h ^ 2 + h ^ (d ^ 2 + d + 2) := Nat.add_le_add h3h hk_le
        _ ≤ h ^ (d ^ 2 + d + 2) + h ^ (d ^ 2 + d + 2) :=
          Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) h2_le) _
        _ = 2 * h ^ (d ^ 2 + d + 2) := by ring
        _ ≤ h * h ^ (d ^ 2 + d + 2) := Nat.mul_le_mul_right _ (by omega)
        _ = h ^ (d ^ 2 + d + 3) := (pow_succ' _ _).symm
        _ ≤ h ^ (5 * d ^ 2 + 2 * d + 4) := Nat.pow_le_pow_right (by omega) hexp_le
        _ = h ^ (2 * d + 4) * ℓ := by dsimp [ℓ]; rw [← pow_add]; congr 1; ring
    have heq := hΘ_disp_eq i
    omega
  have hΔ'i_neg : multicycleDisp Θ' i < 0 := hΘ'_lt0 i hΔi_le
  let m : ℕ := (-multicycleDisp Θ' i).toNat
  have hm_pos : 0 < m := by dsimp [m]; omega
  have hm_eq : (m : ℤ) = -multicycleDisp Θ' i := by dsimp [m]; omega
  have hΔ'_nonneg_out : ∀ p : P, p ∉ R → 0 ≤ multicycleDisp Θ' p := by
    intro p hpR
    apply hΘ'_ge0 p
    have hp_ne_i : p ≠ i := fun hEq ↦ hpR (hEq ▸ hi_R)
    have hpP' : p ∈ P' := by rw [hP'_def]; exact hp_ne_i
    have hμp : h ≤ μ p := by
      change ¬ μ p < h at hpR
      omega
    have hα'p : α' p ≤ b := by
      have h1 : α' p = α ⟨p, hpP'⟩ := by
        have := congr_fun hα'_P' ⟨p, hpP'⟩
        simpa [restrictConfig_apply] using this
      rw [h1]
      have h2 : α ⟨p, hpP'⟩ ≤ configInfNorm α := le_configInfNorm α _
      have h3 : configInfNorm α ≤ (d - 1) * configInfNorm α :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hπp : (pathDisp π p).natAbs ≤ d * b * T.infNorm := by
      have h1 : (pathDisp π p).natAbs ≤ actionL1Norm (pathDisp π) := by
        rw [actionL1Norm_eq_sum]
        exact Finset.single_le_sum (f := fun q ↦ (pathDisp π q).natAbs)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)
      exact le_trans h1 hπ_L1
    have hdb_h : d * b * T.infNorm + b ≤ h := by
      have : d * b * T.infNorm + d * b = h := by dsimp [h]; ring
      have : b ≤ d * b := Nat.le_mul_of_pos_left b (by omega)
      omega
    have heq := hΘ_disp_eq p
    omega
  let η_cfg : P → ℕ := fun p ↦ if p ∈ R then 0 else (multicycleDisp Θ' p).toNat
  have hη_cfg_eq : ∀ p : P,
      (η_cfg p : ℤ) = ((m • singleConfig i) p : ℤ) + multicycleDisp Θ' p := by
    intro p
    dsimp [η_cfg]
    by_cases hpR : p ∈ R
    · simp only [hpR, ↓reduceIte, Nat.cast_zero]
      by_cases hpi : p = i
      · subst hpi; simp [hm_eq]
      · have hpR' : p ∈ R' := ⟨hpR, hpi⟩
        simp [singleConfig_ne hpi, hΘ'_R' p hpR']
    · simp only [hpR, ↓reduceIte]
      have hpi : p ≠ i := fun hEq ↦ hpR (hEq ▸ hi_R)
      have hnn := hΔ'_nonneg_out p hpR
      rw [singleConfig_ne hpi, Nat.cast_zero, mul_zero, zero_add]
      omega
  -- Step 4: Apply `lem:euler` to `Θ'` to get total cycle `θu` at `s₀`, label `u`.
  have hk_le_ℓ : k ≤ ℓ := by
    have hk_le : k ≤ h ^ (d ^ 2 + d + 2) := by
      dsimp [k]
      calc
        d * h ^ (d ^ 2 + d + 1) ≤ h * h ^ (d ^ 2 + d + 1) := Nat.mul_le_mul_right _ hd_le_h
        _ = h ^ (d ^ 2 + d + 2) := (pow_succ' _ _).symm
    have hexp : d ^ 2 + d + 2 ≤ 5 * d ^ 2 := by nlinarith only [hd2]
    exact le_trans hk_le (Nat.pow_le_pow_right (by omega) hexp)
  have hΘ'_tot : G.IsTotalMulticycle Θ' :=
    G.isTotalMulticycle_iff.mpr
      ⟨hΘ'_mc, fun e he ↦ hΘ'_par e he (le_trans hk_le_ℓ (hΘ_par_ge e he))⟩
  rcases euler_lemma G hG_sc hΘ'_tot with ⟨su, θu_raw, hθu_raw, hθu_raw_par⟩
  rcases hθu_raw.rotate_to hG_sc s₀ with ⟨θu, hθu_tot, hθu_rot_par⟩
  have hθu_cyc : G.IsCycle s₀ θu := (G.isTotalCycle_iff.mp hθu_tot).1
  have hθu_par : ∀ e, parikh θu e = multicycleParikh Θ' e :=
    fun e ↦ (hθu_rot_par e).trans (hθu_raw_par e)
  let u : List (Transition P) := pathLabel θu
  have hu_mem : ∀ t ∈ u, t ∈ T.transitions := by
    have := (G.isCycle_iff.mp hθu_cyc).label_mem_net
    rwa [hG_net] at this
  have hu_len : u.length = multicycleLength Θ' := by
    rw [pathLabel_length]
    exact G.length_eq_of_parikh_eq hθu_cyc hΘ'_mc hθu_par
  have hu_disp : ∀ p : P, wordDisp u p = multicycleDisp Θ' p := by
    intro p
    rw [← pathDisp_eq_wordDisp_pathLabel]
    exact G.disp_eq_of_parikh_eq hθu_cyc hΘ'_mc hθu_par p
  have hu_norm_le : u.length * T.infNorm ≤ ℓ := by
    rw [hG_net] at hΘ'_len
    have hEd : G.edges.ncard + d ≤ 2 * h ^ (2 * d + 1) := by
      have hd_pow : d ≤ h ^ (2 * d + 1) :=
        le_trans hd_le_h (le_self_pow₀ (by omega) (by omega))
      omega
    have hexp : d ^ 2 + 3 * d + 3 ≤ 5 * d ^ 2 := by nlinarith only [hd2]
    calc
      u.length * T.infNorm = multicycleLength Θ' * T.infNorm := by rw [hu_len]
      _ ≤ ((G.edges.ncard + d) * (1 + 2 * Fintype.card S_set * T.infNorm) ^ (d * (d + 1))) *
            T.infNorm := Nat.mul_le_mul_right _ hΘ'_len
      _ ≤ (2 * h ^ (2 * d + 1) * h ^ (d * (d + 1))) * h :=
        Nat.mul_le_mul
          (Nat.mul_le_mul hEd (Nat.pow_le_pow_left (Nat.le_of_lt h12ST_lt_h) _)) hT_le_h
      _ = (2 * h) * (h ^ (2 * d + 1) * h ^ (d * (d + 1))) := by ring
      _ ≤ h ^ 2 * (h ^ (2 * d + 1) * h ^ (d * (d + 1))) :=
        Nat.mul_le_mul_right _ (by rw [sq]; exact Nat.mul_le_mul_right h (by omega))
      _ = h ^ (d ^ 2 + 3 * d + 3) := by rw [← pow_add, ← pow_add]; congr 1; ring
      _ ≤ h ^ (5 * d ^ 2) := Nat.pow_le_pow_right (by omega) hexp
  -- Step 5: Lift `u` from `Q` to `P` starting at `η' + m • singleConfig i` via `lem:large`.
  let Q : Set P := Subtype.val '' Q_sub
  have hu_reachQ_sub : ReachWord (u.map fun t ↦ (t.restrict P').restrict Q_sub) s₀.1 s₀.1 :=
    hpath_to_reachQ (G.isCycle_iff.mp hθu_cyc)
  have hQ_memP' : ∀ q : Q, q.1 ∈ P' := by
    rintro ⟨p, ⟨p', _, rfl⟩⟩; exact p'.2
  have hQ_memQsub : ∀ q : Q, (⟨q.1, hQ_memP' q⟩ : P') ∈ Q_sub := by
    rintro ⟨p, ⟨p', hq, rfl⟩⟩; exact hq
  have hη'm_Q : restrictConfig Q (η' + m • singleConfig i) =
      fun q : Q ↦ s₀.1 ⟨⟨q.1, hQ_memP' q⟩, hQ_memQsub q⟩ := by
    funext q
    have hqi : q.1 ≠ i := by
      have hp' := hQ_memP' q
      rwa [hP'_def] at hp'
    have h1 : η' q.1 = η ⟨q.1, hQ_memP' q⟩ := by
      have := congr_fun hη'_P' ⟨q.1, hQ_memP' q⟩
      simpa [restrictConfig_apply] using this
    have h2 : η ⟨q.1, hQ_memP' q⟩ = s₀.1 ⟨⟨q.1, hQ_memP' q⟩, hQ_memQsub q⟩ := by
      have := congr_fun hη_Q ⟨⟨q.1, hQ_memP' q⟩, hQ_memQsub q⟩
      rw [hs₀_val]
      simpa [restrictConfig_apply] using this
    simp only [restrictConfig_apply, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul,
      singleConfig_ne hqi, mul_zero, add_zero, h1, h2]
  have hu_reachQ : ReachWord (u.map (Transition.restrict Q))
      (restrictConfig Q (η' + m • singleConfig i))
      (restrictConfig Q (η' + m • singleConfig i)) := by
    rw [hη'm_Q]
    have htransfer : ∀ (τ : List (Transition P)) (x y : Q_sub → ℕ),
        ReachWord (τ.map fun t ↦ (t.restrict P').restrict Q_sub) x y →
        ReachWord (τ.map (Transition.restrict Q))
          (fun q : Q ↦ x ⟨⟨q.1, hQ_memP' q⟩, hQ_memQsub q⟩)
          (fun q : Q ↦ y ⟨⟨q.1, hQ_memP' q⟩, hQ_memQsub q⟩) := by
      intro τ
      induction τ with
      | nil =>
        intro x y hr
        rw [List.map_nil, reachWord_nil_iff] at hr ⊢
        subst hr; rfl
      | cons t τ ih =>
        intro x y hr
        rw [List.map_cons, reachWord_cons_iff] at hr ⊢
        rcases hr with ⟨z, hst, hrest⟩
        rcases step_iff.mp hst with ⟨γ, hx, hz⟩
        refine ⟨fun q ↦ z ⟨⟨q.1, hQ_memP' q⟩, hQ_memQsub q⟩,
          step_iff.mpr ⟨fun q ↦ γ ⟨⟨q.1, hQ_memP' q⟩, hQ_memQsub q⟩, ?_, ?_⟩, ih z y hrest⟩
        · funext q
          have := congr_fun hx ⟨⟨q.1, hQ_memP' q⟩, hQ_memQsub q⟩
          simpa [Transition.restrict_src, restrictConfig_apply] using this
        · funext q
          have := congr_fun hz ⟨⟨q.1, hQ_memP' q⟩, hQ_memQsub q⟩
          simpa [Transition.restrict_tgt, restrictConfig_apply] using this
    exact htransfer u s₀.1 s₀.1 hu_reachQ_sub
  have hη'm_large : ∀ p : P, p ∉ Q → u.length * T.infNorm ≤ (η' + m • singleConfig i) p := by
    intro p hpQ
    by_cases hpi : p = i
    · rw [hpi]
      have ha_ge1 : 1 ≤ a := Nat.one_le_pow _ _ (by omega)
      have hℓ_ge1 : 1 ≤ ℓ := Nat.one_le_pow _ _ (by omega)
      have hroom : ℓ + (σ.length + wPow.length) * T.infNorm ≤ h ^ (2 * d + 4) * ℓ := by
        have h1 : (σ.length + wPow.length) * T.infNorm ≤ (b + a * ℓ * b) * T.infNorm :=
          Nat.mul_le_mul_right _ (Nat.add_le_add hσ_len hwPow_len)
        have h2 : ℓ + (b + a * ℓ * b) * T.infNorm ≤ h * a * ℓ := by
          have hha : h * a * ℓ = d * b * a * ℓ + d * b * T.infNorm * a * ℓ := by
            dsimp [h]; ring
          have hℓ_le : ℓ ≤ d * b * a * ℓ := by
            calc
              ℓ = 1 * ℓ := (one_mul ℓ).symm
              _ ≤ (d * b * a) * ℓ :=
                Nat.mul_le_mul_right ℓ (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) ha_ge1)
          have hT_le : (b + a * ℓ * b) * T.infNorm ≤ d * b * T.infNorm * a * ℓ := by
            have hba : b ≤ a * ℓ * b := Nat.le_mul_of_pos_left b (Nat.mul_pos ha_ge1 hℓ_ge1)
            calc
              (b + a * ℓ * b) * T.infNorm ≤ (a * ℓ * b + a * ℓ * b) * T.infNorm :=
                Nat.mul_le_mul_right _ (Nat.add_le_add_right hba _)
              _ = 2 * (b * T.infNorm * a * ℓ) := by ring
              _ ≤ d * (b * T.infNorm * a * ℓ) := Nat.mul_le_mul_right _ hd2
              _ = d * b * T.infNorm * a * ℓ := by ring
          omega
        have hha_eq : h * a * ℓ = h ^ (2 * d + 4) * ℓ := by
          dsimp [a]; rw [← pow_succ', show 2 * d + 3 + 1 = 2 * d + 4 by omega]
        omega
      have hsum : σ.length * T.infNorm + wPow.length * T.infNorm =
          (σ.length + wPow.length) * T.infNorm := by ring
      have hη'i : ℓ ≤ η' i := by omega
      have hle_m : η' i ≤ (η' + m • singleConfig i) i := by simp
      omega
    · have hpP' : p ∈ P' := by rw [hP'_def]; exact hpi
      have hpnotQsub : (⟨p, hpP'⟩ : P') ∉ Q_sub := fun hq ↦ hpQ ⟨⟨p, hpP'⟩, hq, rfl⟩
      have hη'p : η' p = η ⟨p, hpP'⟩ := by
        have := congr_fun hη'_P' ⟨p, hpP'⟩
        simpa [restrictConfig_apply] using this
      have h1 : ℓ ≤ η ⟨p, hpP'⟩ := hη_large ⟨p, hpP'⟩ hpnotQsub
      have h2 : η' p ≤ (η' + m • singleConfig i) p := by simp
      omega
  rcases reachWord_lift_of_large hu_mem hu_reachQ hη'm_large with ⟨γ_after, hu_run, _, _⟩
  have hγ_after_eq : γ_after = η' + η_cfg := by
    funext p
    have hdisp := hu_run.displacement_eq p
    rw [hu_disp p] at hdisp
    have hcfg := hη_cfg_eq p
    simp only [Pi.add_apply, Nat.cast_add] at hdisp ⊢
    omega
  rw [hγ_after_eq] at hu_run
  -- Step 6: Chain runs to reach `(T, F)`-stabilized `μ + η_cfg` from `ρL + (n - 1 + m) • i`.
  have hreach_big : T.Reachable (ρL + (n - 1 + m) • singleConfig i) (μ + η_cfg) := by
    have hstart : ρL + (n - 1 + m) • singleConfig i = ρ' + m • singleConfig i := by
      rw [add_nsmul, add_assoc]
    rw [hstart]
    have h1 : T.Reachable (ρ' + m • singleConfig i) (η' + m • singleConfig i) :=
      hadd ρ' η' (m • singleConfig i)
        (PetriNet.reachable_iff.mpr ⟨σ ++ wPow,
          fun t ht ↦ (List.mem_append.mp ht).elim (hσ_mem t) (hwPow_mem t),
          hα'_run.comp hη'_run⟩)
    have h2 : T.Reachable (η' + m • singleConfig i) (η' + η_cfg) :=
      PetriNet.reachable_iff.mpr ⟨u, hu_mem, hu_run⟩
    have h3 : T.Reachable (η' + η_cfg) (μ + η_cfg) :=
      hadd η' μ η_cfg
        (PetriNet.reachable_iff.mpr ⟨σEPow ++ σ',
          fun t ht ↦ (List.mem_append.mp ht).elim (hσEPow_mem t) (hσ'_mem t),
          hδ'_run.comp hσ'_run⟩)
    exact T.reachable_trans h1 (T.reachable_trans h2 h3)
  have hμη_R : restrictConfig R (μ + η_cfg) ≤ restrictConfig R μ := by
    intro r
    simp [restrictConfig_apply, η_cfg, r.2]
  exact hnot_zero_of_ge (n - 1 + m) (by omega) (μ + η_cfg) hreach_big (hstab_R _ hμη_R)

/-! ### Theorem 1 (`thm:main`, `main.tex:219-222, 438-556`) -/

/-- Theorem 1 (`thm:main`, `main.tex:219-222`): every protocol `(P, →*, ρ_L, I, γ)` with finite
interaction-width stably computing the counting predicate `φ_{i ≥ n}` satisfies
`n ≤ (4 + 4 · width(→*) + 2 · |ρ_L|)^{|P|^{(|P|+2)^2}}`. -/
theorem state_complexity_lower_bound {P : Type u} [Fintype P]
    (prot : Protocol P) (hfin : prot.HasFiniteWidth)
    {i : P} (hi : i ∈ prot.initial) {n : ℕ}
    (hcomp : prot.StablyComputes (countingPredicate prot.initial i hi n)) :
    n ≤ (4 + 4 * prot.finiteWidth hfin + 2 * prot.leaderCount) ^
      (Fintype.card P ^ (Fintype.card P + 2) ^ 2) := by
  classical
  by_cases hn1 : n ≤ 1
  · exact le_trans hn1 (Nat.one_le_pow _ _ (by omega))
  have hn2 : 2 ≤ n := by omega
  set wFin := prot.finiteWidth hfin
  set T : PetriNet P := PetriNet.ofRelWidth prot.rel wFin
  have hT_eq : T.Reachable = prot.rel :=
    PetriNet.ofRelWidth_reachable_eq prot.rel_refl (fun h₁ h₂ ↦ prot.rel_trans h₁ h₂)
      prot.rel_add (prot.hasWidthBound_finiteWidth hfin)
  have hT_infNorm : T.infNorm ≤ wFin := PetriNet.ofRelWidth_infNorm_le prot.rel wFin
  have hρL_infNorm : configInfNorm prot.leader ≤ prot.leaderCount := by
    rw [Protocol.leaderCount_eq]
    exact configInfNorm_le_configSize prot.leader
  set F : Set P := prot.output ⁻¹' {Output.zero}
  have hstab_iff : ∀ α : P → ℕ, T.IsStabilized F α ↔ IsZeroStable prot.rel prot.output α :=
    fun α ↦ protocol_isStabilized_iff_isZeroStable prot T hT_eq.symm α
  have hreach_zero : ∀ m < n, ∀ γ : P → ℕ,
      T.Reachable (prot.leader + m • singleConfig i) γ →
      ∃ μ : P → ℕ, T.Reachable γ μ ∧ T.IsStabilized F μ := by
    intro m hm γ hγ
    let ρm : prot.initial → ℕ := m • singleConfig ⟨i, hi⟩
    have hext : extendConfig prot.initial ρm = m • singleConfig i :=
      extendConfig_smul_singleConfig hi m
    have hpred : countingPredicate prot.initial i hi n ρm = false := by
      rw [countingPredicate_eq_false_iff]; simpa [ρm] using hm
    have hγ' : prot.rel (prot.leader + extendConfig prot.initial ρm) γ := by
      rw [hext, ← hT_eq]; exact hγ
    rcases (Protocol.stablyComputes_iff.mp hcomp) ρm γ hγ' with ⟨μ, hγμ, hμstab⟩
    rw [hpred, isOutputStable_false_iff] at hμstab
    exact ⟨μ, hT_eq.symm ▸ hγμ, (hstab_iff μ).mpr hμstab⟩
  have hnot_zero_of_ge : ∀ m : ℕ, n ≤ m → ∀ μ : P → ℕ,
      T.Reachable (prot.leader + m • singleConfig i) μ → ¬ T.IsStabilized F μ := by
    intro m hm μ hμ hstab
    let ρm : prot.initial → ℕ := m • singleConfig ⟨i, hi⟩
    have hext : extendConfig prot.initial ρm = m • singleConfig i :=
      extendConfig_smul_singleConfig hi m
    have hpred : countingPredicate prot.initial i hi n ρm = true := by
      rw [countingPredicate_eq_true_iff]; simpa [ρm] using hm
    have hμ' : prot.rel (prot.leader + extendConfig prot.initial ρm) μ := by
      rw [hext, ← hT_eq]; exact hμ
    rcases (Protocol.stablyComputes_iff.mp hcomp) ρm μ hμ' with ⟨δ, hμδ, hδstab⟩
    rw [hpred, isOutputStable_true_iff] at hδstab
    exact not_reach_oneStable_of_zeroStable prot ((hstab_iff μ).mp hstab) hδstab hμδ
  have hTpos : 0 < T.infNorm := infNorm_pos_of_counting hn2 hreach_zero hnot_zero_of_ge
  set d := Fintype.card P
  have hd2 : 2 ≤ d :=
    card_ge_two_of_counting prot hT_eq hi hn2 hcomp hreach_zero hnot_zero_of_ge
  -- Parameters `b, h, a, ℓ` (`main.tex:458-463`).
  set b := extractBound (d - 1) T.infNorm (configInfNorm prot.leader)
  set h := d * (1 + T.infNorm) * b
  set a := h ^ (2 * d + 3)
  set ℓ := h ^ (5 * d ^ 2)
  have hb_eq_pow : b = (4 + 4 * T.infNorm + 2 * configInfNorm prot.leader) ^
      ((d - 1) ^ (d - 1) * (1 + (2 + (d - 1) ^ (d - 1)) ^ d)) := by
    dsimp [b]; rw [extractBound_eq, show (d - 1) + 1 = d by omega]
  have hb_ge4 : 4 ≤ b := by
    have hexp : 1 ≤ (d - 1) ^ (d - 1) * (1 + (2 + (d - 1) ^ (d - 1)) ^ d) :=
      Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (by omega)
    rw [hb_eq_pow]
    exact le_trans (by omega) (le_self_pow₀ (by omega) (by omega))
  have hh_ge16 : 16 ≤ h := by
    have h1 : 2 ≤ 1 + T.infNorm := by omega
    calc
      16 = 2 * 2 * 4 := by decide
      _ ≤ d * (1 + T.infNorm) * b := Nat.mul_le_mul (Nat.mul_le_mul hd2 h1) hb_ge4
  have hT_le_h : T.infNorm ≤ h := by
    have : 1 + T.infNorm ≤ d * (1 + T.infNorm) * b :=
      le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < d))
        (Nat.le_mul_of_pos_right _ (by omega : 0 < b))
    omega
  have hb_le_h : b ≤ h := Nat.le_mul_of_pos_left b (Nat.mul_pos (by omega) (by omega))
  -- Apply `thm:extract` on `P' = P \ {i}`.
  let P' : Set P := {p | p ≠ i}
  have hcardP' : Fintype.card P' = d - 1 := by
    have heq : P' = ({i} : Set P)ᶜ := by ext p; simp [P']
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, heq]
    have h1 := Set.ncard_compl_add_ncard ({i} : Set P)
    rw [Set.ncard_singleton, Nat.card_eq_fintype_card] at h1
    omega
  let T' : PetriNet P' := T.restrict P'
  let ρL' : P' → ℕ := restrictConfig P' prot.leader
  rcases extract_bottom_config T' ρL' with
    ⟨σ_sub, w_sub, Q_sub, α, β, hσ_sub_mem, hw_sub_mem, hσ_sub_run, hw_sub_run,
     hαβ_Q, hαβ_lt, hα_bot, hcomp_le_raw, hσ_len_raw, hw_len_raw, hα_norm_raw, _⟩
  have hb'_le_b : extractBound (Fintype.card P') T'.infNorm (configInfNorm ρL') ≤ b := by
    rw [hcardP']
    exact extractBound_mono (T.restrict_infNorm_le P') (configInfNorm_restrict_le P' prot.leader)
  have hcomp_le : ((T'.restrict Q_sub).component (restrictConfig Q_sub α)).ncard ≤ b :=
    le_trans hcomp_le_raw hb'_le_b
  have hα_norm : (d - 1) * configInfNorm α ≤ b := by
    rw [← hcardP']; exact le_trans hα_norm_raw hb'_le_b
  rcases exists_lift_word_restrict hσ_sub_mem with ⟨σ, hσ_mem, hσ_map, hσ_len_eq⟩
  rcases exists_lift_word_restrict hw_sub_mem with ⟨w, hw_mem, hw_map, hw_len_eq⟩
  have hσ_len : σ.length ≤ b := hσ_len_eq ▸ le_trans hσ_len_raw hb'_le_b
  have hw_len : w.length ≤ b := hw_len_eq ▸ le_trans hw_len_raw hb'_le_b
  rw [← hσ_map] at hσ_sub_run
  rw [← hw_map] at hw_sub_run
  -- Construct control-state net `G` on the bottom component `S_set`.
  rcases controlStateNet_of_bottom T P' Q_sub α hα_bot with
    ⟨hS_fin, hG_sc, hE_card_fn, hpath_to_reachQ, hreach_to_path⟩
  let s₀_val : Q_sub → ℕ := restrictConfig Q_sub α
  let S_set : Set (Q_sub → ℕ) := (T'.restrict Q_sub).component s₀_val
  let : Fintype S_set := hS_fin.fintype
  let s₀ : S_set := ⟨s₀_val, (T'.restrict Q_sub).mem_component_self s₀_val⟩
  have : Nonempty S_set := ⟨s₀⟩
  let tQ : Transition P → Transition Q_sub := fun t ↦ (t.restrict P').restrict Q_sub
  let toQ : (P → ℕ) → (Q_sub → ℕ) := fun γ ↦ restrictConfig Q_sub (restrictConfig P' γ)
  let G : ControlStatePetriNet P S_set :=
    { net := T
      edges := {e : S_set × Transition P × S_set |
        e.2.1 ∈ T.transitions ∧ Step (tQ e.2.1) e.1.1 e.2.2.1}
      edges_subset := fun _ he ↦ he.1 }
  have hS_card : Fintype.card S_set ≤ b := by
    have h1 : Fintype.card S_set = S_set.ncard := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    rw [h1]; exact hcomp_le
  have hE_le : G.edges.ncard ≤ h ^ (2 * d + 1) := by
    have h1T : 1 + T.infNorm ≤ h :=
      le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < d))
        (Nat.le_mul_of_pos_right _ (by omega : 0 < b))
    have hT_card_le : T.transitions.ncard ≤ h ^ (2 * d) :=
      le_trans T.ncard_transitions_le (Nat.pow_le_pow_left h1T _)
    calc
      G.edges.ncard ≤ Fintype.card S_set * T.transitions.ncard := hE_card_fn
      _ ≤ h * h ^ (2 * d) := Nat.mul_le_mul (le_trans hS_card hb_le_h) hT_card_le
      _ = h ^ (2 * d + 1) := by rw [← pow_succ', add_comm]
  -- Total cycle `θE` at `s₀` via `lem:total`.
  rcases exists_total_cycle_le G hG_sc with ⟨sE, θE_raw, hθE_raw, hθE_raw_len⟩
  rcases hθE_raw.rotate_to hG_sc s₀ with ⟨θE, hθE_tot, hθE_par⟩
  have hθE_cyc : G.IsCycle s₀ θE := (G.isTotalCycle_iff.mp hθE_tot).1
  have hθE_len : θE.length ≤ G.edges.ncard * Fintype.card S_set := by
    have heq_len : θE.length = θE_raw.length := by
      rw [(G.isCycle_iff.mp hθE_cyc).length_eq_sum_parikh,
        (G.isCycle_iff.mp (G.isTotalCycle_iff.mp hθE_raw).1).length_eq_sum_parikh]
      exact Finset.sum_congr rfl fun e _ ↦ hθE_par e
    rw [heq_len]; exact hθE_raw_len
  let σE : List (Transition P) := pathLabel θE
  have hσE_mem : ∀ t ∈ σE, t ∈ T.transitions := (G.isCycle_iff.mp hθE_cyc).label_mem_net
  have hσE_norm : T.infNorm * σE.length ≤ a := by
    have hlen : σE.length ≤ h ^ (2 * d + 2) := by
      rw [pathLabel_length]
      calc
        θE.length ≤ G.edges.ncard * Fintype.card S_set := hθE_len
        _ ≤ h ^ (2 * d + 1) * h := Nat.mul_le_mul hE_le (le_trans hS_card hb_le_h)
        _ = h ^ (2 * d + 2) := (pow_succ h _).symm
    calc
      T.infNorm * σE.length ≤ h * h ^ (2 * d + 2) := Nat.mul_le_mul hT_le_h hlen
      _ = h ^ (2 * d + 3) := by rw [← pow_succ', add_comm]
  -- Pump `w` `a * ℓ` times on `P'` via `ReachWord.iterate_of_le`, then lift `σE^ℓ`.
  have hα_le_β : α ≤ β := by
    intro p
    by_cases hp : p ∈ Q_sub
    · exact Nat.le_of_eq (by simpa [restrictConfig_apply] using congr_fun hαβ_Q ⟨p, hp⟩)
    · exact Nat.le_of_lt (hαβ_lt p hp)
  let η : P' → ℕ := fun p ↦ α p + a * ℓ * (β p - α p)
  let wPow : List (Transition P) := (List.replicate (a * ℓ) w).flatten
  have hwPow_mem : ∀ t ∈ wPow, t ∈ T.transitions := fun t ht ↦ hw_mem t (mem_flatten_replicate ht)
  have hwPow_len : wPow.length = a * ℓ * w.length := length_flatten_replicate (a * ℓ) w
  have hη_run : ReachWord (wPow.map (Transition.restrict P')) α η := by
    rw [map_flatten_replicate]
    exact hw_sub_run.iterate_of_le hα_le_β (a * ℓ)
  have hη_Q : restrictConfig Q_sub η = restrictConfig Q_sub α := by
    funext q
    have hq : α q.1 = β q.1 := by simpa [restrictConfig_apply] using congr_fun hαβ_Q q
    simp only [restrictConfig_apply, η, ← hq, Nat.sub_self, mul_zero, add_zero]
  have hη_large : ∀ p : P', p ∉ Q_sub → a * ℓ ≤ η p := by
    intro p hp
    have hlt := hαβ_lt p hp
    dsimp [η]
    have h1 : 1 ≤ β p - α p := by omega
    calc
      a * ℓ = a * ℓ * 1 := (mul_one _).symm
      _ ≤ a * ℓ * (β p - α p) := Nat.mul_le_mul_left _ h1
      _ ≤ α p + a * ℓ * (β p - α p) := Nat.le_add_left _ _
  let σEPow : List (Transition P) := (List.replicate ℓ σE).flatten
  have hσEPow_mem : ∀ t ∈ σEPow, t ∈ T.transitions :=
    fun t ht ↦ hσE_mem t (mem_flatten_replicate ht)
  have hσEPow_len : σEPow.length = ℓ * σE.length := length_flatten_replicate ℓ σE
  have hσEPow_reachQ :
      ReachWord ((σEPow.map (Transition.restrict P')).map (Transition.restrict Q_sub))
        (restrictConfig Q_sub η) s₀_val := by
    rw [hη_Q]
    have hmap : (σEPow.map (Transition.restrict P')).map (Transition.restrict Q_sub) =
        (List.replicate ℓ (σE.map tQ)).flatten := by
      rw [List.map_map, map_flatten_replicate]; rfl
    rw [hmap]
    exact (hpath_to_reachQ (G.isCycle_iff.mp hθE_cyc)).iterate_self ℓ
  have hσEPow_mem' : ∀ t ∈ σEPow.map (Transition.restrict P'), t ∈ T'.transitions := by
    intro t ht
    rcases List.mem_map.mp ht with ⟨t₀, ht₀, rfl⟩
    exact PetriNet.mem_restrict_iff.mpr ⟨t₀, hσEPow_mem t₀ ht₀, rfl⟩
  have hη_large_σE : ∀ p : P', p ∉ Q_sub →
      (σEPow.map (Transition.restrict P')).length * T'.infNorm ≤ η p := by
    intro p hp
    rw [List.length_map, hσEPow_len]
    calc
      ℓ * σE.length * T'.infNorm ≤ ℓ * σE.length * T.infNorm :=
        Nat.mul_le_mul_left _ (T.restrict_infNorm_le P')
      _ = (T.infNorm * σE.length) * ℓ := by ring
      _ ≤ a * ℓ := Nat.mul_le_mul_right ℓ hσE_norm
      _ ≤ η p := hη_large p hp
  rcases reachWord_lift_of_large hσEPow_mem' hσEPow_reachQ hη_large_σE with ⟨δ, hδ_run, hδ_Q, _⟩
  have hprefix_norm :
      (σ.length + wPow.length + σEPow.length) * T.infNorm ≤ h ^ (2 * d + 4) * ℓ := by
    have h1 : 1 ≤ a * ℓ :=
      Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))
    have hb1 : b ≤ a * ℓ * b := Nat.le_mul_of_pos_left b h1
    have ha1 : ℓ * a ≤ a * ℓ * b := by
      rw [mul_comm ℓ a]; exact Nat.le_mul_of_pos_right _ (by omega)
    calc
      (σ.length + wPow.length + σEPow.length) * T.infNorm
          = (σ.length + a * ℓ * w.length) * T.infNorm + ℓ * (T.infNorm * σE.length) := by
            rw [hwPow_len, hσEPow_len]; ring
      _ ≤ (b + a * ℓ * b) * T.infNorm + ℓ * a :=
          Nat.add_le_add
            (Nat.mul_le_mul_right _ (Nat.add_le_add hσ_len (Nat.mul_le_mul_left _ hw_len)))
            (Nat.mul_le_mul_left ℓ hσE_norm)
      _ ≤ (a * ℓ * b + a * ℓ * b) * T.infNorm + a * ℓ * b :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_right hb1 _)) ha1
      _ = (2 * T.infNorm + 1) * b * (a * ℓ) := by ring
      _ ≤ (d * (1 + T.infNorm)) * b * (a * ℓ) := by
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul_right
          have : 2 * (1 + T.infNorm) ≤ d * (1 + T.infNorm) := Nat.mul_le_mul_right _ hd2
          omega
      _ = h * a * ℓ := by ring
      _ = h ^ (2 * d + 4) * ℓ := by
          dsimp [a]; rw [← pow_succ', show 2 * d + 3 + 1 = 2 * d + 4 by omega]
  -- Prove `n ≤ h^{2d + 4} * ℓ` by contradiction.
  have hn_le_hpow : n ≤ h ^ (2 * d + 4) * ℓ := by
    by_contra hgt
    push Not at hgt
    let ρ' : P → ℕ := prot.leader + (n - 1) • singleConfig i
    have hρ'_P' : restrictConfig P' ρ' = ρL' := by
      funext p
      simp only [restrictConfig_apply, ρ', ρL', Pi.add_apply, Pi.smul_apply, nsmul_eq_mul,
        singleConfig_ne p.2, mul_zero, add_zero]
    have hρ'_i : n - 1 ≤ ρ' i := by simp [ρ']
    have hρ'_large_σ : ∀ p : P, p ∉ P' → σ.length * T.infNorm ≤ ρ' p := by
      intro p hp
      have hpi : p = i := by by_contra hne; exact hp hne
      rw [hpi]
      have : σ.length * T.infNorm ≤ (σ.length + wPow.length + σEPow.length) * T.infNorm :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    rcases reachWord_lift_of_large hσ_mem (hρ'_P'.symm ▸ hσ_sub_run) hρ'_large_σ with
      ⟨α', hα'_run, hα'_P', hα'_low⟩
    have hα'_large_w : ∀ p : P, p ∉ P' → wPow.length * T.infNorm ≤ α' p := by
      intro p hp
      have hpi : p = i := by by_contra hne; exact hp hne
      rw [hpi]
      have hlow := hα'_low i (by simp [P'])
      have hsum : σ.length * T.infNorm + wPow.length * T.infNorm ≤
          (σ.length + wPow.length + σEPow.length) * T.infNorm := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    rcases reachWord_lift_of_large hwPow_mem (hα'_P'.symm ▸ hη_run) hα'_large_w with
      ⟨η', hη'_run, hη'_P', hη'_low⟩
    have hη'_large_σE : ∀ p : P, p ∉ P' → σEPow.length * T.infNorm ≤ η' p := by
      intro p hp
      have hpi : p = i := by by_contra hne; exact hp hne
      rw [hpi]
      have hlow1 := hα'_low i (by simp [P'])
      have hlow2 := hη'_low i (by simp [P'])
      have hsum : σ.length * T.infNorm + wPow.length * T.infNorm + σEPow.length * T.infNorm =
          (σ.length + wPow.length + σEPow.length) * T.infNorm := by ring
      omega
    rcases reachWord_lift_of_large hσEPow_mem (hη'_P'.symm ▸ hδ_run) hη'_large_σE with
      ⟨δ', hδ'_run, hδ'_P', _⟩
    have hρ'_to_δ' : T.Reachable ρ' δ' :=
      PetriNet.reachable_iff.mpr ⟨(σ ++ wPow) ++ σEPow,
        fun t ht ↦ by
          rcases List.mem_append.mp ht with h12 | h3
          · exact (List.mem_append.mp h12).elim (hσ_mem t) (hwPow_mem t)
          · exact hσEPow_mem t h3,
        (hα'_run.comp hη'_run).comp hδ'_run⟩
    rcases hreach_zero (n - 1) (by omega) δ' hρ'_to_δ' with ⟨μ, hδ'_to_μ, hμ_stab⟩
    rcases PetriNet.reachable_iff.mp hδ'_to_μ with ⟨σ', hσ'_mem, hσ'_run⟩
    -- Lift `wPow` and `σ'` to `G` and decompose `σ'`.
    have htoQ_α' : toQ α' = s₀_val := by dsimp [toQ, s₀_val]; rw [hα'_P']
    have htoQ_η' : toQ η' = s₀_val := by dsimp [toQ, s₀_val]; rw [hη'_P', hη_Q]
    have htoQ_δ' : toQ δ' = s₀_val := by dsimp [toQ, s₀_val]; rw [hδ'_P', hδ_Q]
    have hα'_S : toQ α' ∈ S_set := htoQ_α'.symm ▸ s₀.2
    rcases hreach_to_path wPow α' η' hα'_S hwPow_mem hη'_run with ⟨hη'_S, πw_raw, hπw_raw, hπw_lab⟩
    have hπw_cyc : G.IsCycle s₀ πw_raw := by
      rw [G.isCycle_iff]
      have h1 : (⟨toQ α', hα'_S⟩ : S_set) = s₀ := Subtype.ext htoQ_α'
      have h2 : (⟨toQ η', hη'_S⟩ : S_set) = s₀ := Subtype.ext htoQ_η'
      rw [h1, h2] at hπw_raw
      exact hπw_raw
    have hδ'_S : toQ δ' ∈ S_set := htoQ_δ'.symm ▸ s₀.2
    rcases hreach_to_path σ' δ' μ hδ'_S hσ'_mem hσ'_run with ⟨hμ_S, πσ'_raw, hπσ'_raw, hπσ'_lab⟩
    have hπσ'_path : G.IsPath s₀ πσ'_raw ⟨toQ μ, hμ_S⟩ :=
      (Subtype.ext htoQ_δ' : (⟨toQ δ', hδ'_S⟩ : S_set) = s₀) ▸ hπσ'_raw
    rcases hπσ'_path.decompose_multicycle_elementary with ⟨Θ_σ', π, hΘ_σ'_mc, hπ_elem, hπ_par⟩
    let Θ : List (List (S_set × Transition P × S_set)) :=
      πw_raw :: (List.replicate ℓ θE ++ Θ_σ')
    have hΘ_mc : G.IsMulticycle Θ := by
      rw [G.isMulticycle_iff]
      intro c hc
      rcases List.mem_cons.mp hc with rfl | htail
      · exact ⟨s₀, hπw_cyc⟩
      · rcases List.mem_append.mp htail with hrep | htail'
        · exact ⟨s₀, List.eq_of_mem_replicate hrep ▸ hθE_cyc⟩
        · exact (G.isMulticycle_iff.mp hΘ_σ'_mc) c htail'
    have hΘ_par_ge : ∀ e ∈ G.edges, ℓ ≤ multicycleParikh Θ e := by
      intro e he
      have hpos : 1 ≤ parikh θE e := (G.isTotalCycle_iff.mp hθE_tot).2 e he
      simp only [Θ, multicycleParikh_cons, multicycleParikh_append, multicycleParikh_replicate]
      calc
        ℓ = ℓ * 1 := (mul_one ℓ).symm
        _ ≤ ℓ * parikh θE e := Nat.mul_le_mul_left ℓ hpos
        _ ≤ parikh πw_raw e + (ℓ * parikh θE e + multicycleParikh Θ_σ' e) := by omega
    have hΘ_disp_eq : ∀ p : P, multicycleDisp Θ p + pathDisp π p = (μ p : ℤ) - (α' p : ℤ) := by
      intro p
      have hσ'_disp : pathDisp πσ'_raw p = multicycleDisp Θ_σ' p + pathDisp π p := by
        rw [hπσ'_path.pathDisp_eq_sum_parikh p, hΘ_σ'_mc.disp_eq_sum_parikh p,
          (G.isElementaryPath_iff.mp hπ_elem).1.pathDisp_eq_sum_parikh p, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [hπ_par e]; push_cast; ring
      have hw_disp : pathDisp πw_raw p = wordDisp wPow p := by
        rw [pathDisp_eq_wordDisp_pathLabel, hπw_lab]
      have hσE_disp : multicycleDisp (List.replicate ℓ θE) p = wordDisp σEPow p := by
        rw [multicycleDisp_replicate, pathDisp_eq_wordDisp_pathLabel, wordDisp_flatten_replicate]
      have hσ'_lab_disp : pathDisp πσ'_raw p = wordDisp σ' p := by
        rw [pathDisp_eq_wordDisp_pathLabel, hπσ'_lab]
      have htot_disp := ((hη'_run.comp hδ'_run).comp hσ'_run).displacement_eq p
      simp only [wordDisp_append] at htot_disp
      simp only [Θ, multicycleDisp_cons, multicycleDisp_append]
      rw [hw_disp, hσE_disp]
      linarith only [hσ'_disp, hσ'_lab_disp, htot_disp]
    have hπ_L1 : actionL1Norm (pathDisp π) ≤ d * b * T.infNorm :=
      le_trans hπ_elem.actionL1Norm_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left d hS_card))
    have hbasis_exp : T.infNorm * (1 + T.infNorm) ^ (d ^ d) ≤ h := by
      have hexp := main_exp_ge_pow_self hd2
      have hpow_le : (1 + T.infNorm) ^ (d ^ d) ≤ b := by
        rw [hb_eq_pow]
        exact le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) hexp)
      have h1 : T.infNorm ≤ d * (1 + T.infNorm) :=
        le_trans (by omega : T.infNorm ≤ 1 + T.infNorm) (Nat.le_mul_of_pos_left _ (by omega))
      exact Nat.mul_le_mul h1 hpow_le
    exact main_contradiction_step hd2 hTpos hnot_zero_of_ge hb_ge4 hbasis_exp rfl hα_norm hη_Q
      hS_card rfl hG_sc hE_le (s₀ := s₀) rfl (fun hπ ↦ hpath_to_reachQ hπ)
      hσ_mem hwPow_mem hσEPow_mem hσ'_mem hσ_len
      (hwPow_len ▸ Nat.mul_le_mul_left _ hw_len)
      hα'_run hη'_run hδ'_run hσ'_run hα'_P' hη'_P'
      (fun p hp ↦ le_trans (Nat.le_mul_of_pos_left ℓ (Nat.one_le_pow _ _ (by omega)))
        (hη_large p hp))
      hμ_stab hΘ_mc hΘ_par_ge hΘ_disp_eq hπ_L1 hgt
  -- Final numerical bound (`main.tex:552-555`).
  have hh_le_b2 : h ≤ b ^ 2 := by
    have hdT_le_b : d * (1 + T.infNorm) ≤ b := by
      have h1 : d * (1 + T.infNorm) ≤ (2 + 2 * T.infNorm) ^ d := by
        calc
          d * (1 + T.infNorm) ≤ 2 ^ d * (1 + T.infNorm) ^ d :=
            Nat.mul_le_mul (nat_le_two_pow d) (le_self_pow₀ (by omega) (by omega))
          _ = (2 * (1 + T.infNorm)) ^ d := (mul_pow _ _ _).symm
          _ = (2 + 2 * T.infNorm) ^ d := by ring_nf
      have hd_le_exp : d ≤ (d - 1) ^ (d - 1) * (1 + (2 + (d - 1) ^ (d - 1)) ^ d) :=
        le_trans (le_self_pow₀ (by omega) (by omega)) (main_exp_ge_pow_self hd2)
      rw [hb_eq_pow]
      exact le_trans h1 (le_trans (Nat.pow_le_pow_left (by omega) d)
        (Nat.pow_le_pow_right (by omega) hd_le_exp))
    calc
      h = d * (1 + T.infNorm) * b := rfl
      _ ≤ b * b := Nat.mul_le_mul_right b hdT_le_b
      _ = b ^ 2 := (sq b).symm
  have hbase_le : 4 + 4 * T.infNorm + 2 * configInfNorm prot.leader ≤
      4 + 4 * wFin + 2 * prot.leaderCount := by omega
  have hexp_le := main_exponent_le hd2
  calc
    n ≤ h ^ (2 * d + 4) * ℓ := hn_le_hpow
    _ = h ^ (5 * d ^ 2 + 2 * d + 4) := by dsimp [ℓ]; rw [← pow_add]; congr 1; ring
    _ ≤ (b ^ 2) ^ (5 * d ^ 2 + 2 * d + 4) := Nat.pow_le_pow_left hh_le_b2 _
    _ = (4 + 4 * T.infNorm + 2 * configInfNorm prot.leader) ^
          (2 * ((d - 1) ^ (d - 1) * (1 + (2 + (d - 1) ^ (d - 1)) ^ d)) *
            (5 * d ^ 2 + 2 * d + 4)) := by
      rw [hb_eq_pow, ← pow_mul, ← pow_mul]
      congr 1; ring
    _ ≤ (4 + 4 * wFin + 2 * prot.leaderCount) ^
          (2 * ((d - 1) ^ (d - 1) * (1 + (2 + (d - 1) ^ (d - 1)) ^ d)) *
            (5 * d ^ 2 + 2 * d + 4)) := Nat.pow_le_pow_left hbase_le _
    _ ≤ (4 + 4 * wFin + 2 * prot.leaderCount) ^ (d ^ ((d + 2) ^ 2)) :=
      Nat.pow_le_pow_right (by omega) hexp_le

end Papers.arxiv_2109_15171
