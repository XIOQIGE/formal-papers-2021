module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Peñaloza, "An Upper Bound for
   Provenance in ELHr", arXiv:2108.12774, https://arxiv.org/abs/2108.12774. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12774.ARA
public import Papers.arxiv_2108_12774.WeightedAutomaton
public import Papers.arxiv_2108_12774.NonCommutative
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Appendix A: ARA Succinctness and Exponential Provenance Blowup

This module formalizes both constructions and claims from Appendix A of `arXiv:2108.12774`:

1. **Appendix A.1 (`app:succ`, `main.tex:1233-1281`) — ARA Succinctness**:
   For every $n \ge 1$, the hierarchical ARA `expARA a n` has exact size $3n$ (`expARA_size`)
   and accepts the singleton language $\{a^{2^n}\}$ (`expARA_language`), whereas any finite NFA
   accepting $\{a^{2^n}\}$ requires at least $2^n + 1$ states (`nfa_replicate_card_ge`,
   `nfa_exp_card_ge`).
2. **Appendix A.2 (`app:computation`, `main.tex:1283-1330`) — Behaviour Computation (Minecraft
   Sword $\mathcal{T}_n$)**:
   For every $n \in \mathbb{N}$, the annotated TBox `minecraftSwordTBox n` has $4n$ atomic
   subsumption axioms and its exact set of commutative Trio provenance monomials for
   $A_0 \sqsubseteq A_n$ consists of the $2^n$ distinct branch-choice monomials
   `minecraftSwordChoice n f` ($f : \mathrm{Fin}\, n \to \mathrm{Bool}$), giving exact
   cardinality $2^n$ (`minecraftSword_entails_iff`, `minecraftSword_monomials_card`,
   `minecraftSword_ARA_monomials_card`).

## Main definitions

* `expARA`: $3n$-state ARA accepting $\{a^{2^n}\}$ (`main.tex:1241-1249`).
* `minecraftSwordTBox`: the $4n$-axiom TBox $\mathcal{T}_n$ (`main.tex:1289-1293`).
* `minecraftSwordChoice`: the $2^n$ provenance monomials $m_1 \cdots m_n$ with
  $m_i \in \{u_i v_i, w_i x_i\}$.

## Main results

* `expARA_size`, `expARA_componentLanguage`, `expARA_language`: size $3n$ and exact language
  $\{a^{2^n}\}$ for `expARA`.
* `nfa_replicate_card_ge`, `nfa_exp_card_ge`: exponential state lower bound ($> 2^n$ states) for
  any finite NFA accepting $\{a^{2^n}\}$.
* `minecraftSword_entails_iff`, `minecraftSwordChoice_injective`, `minecraftSword_monomials_card`,
  `minecraftSword_ARA_monomials_card`: exact characterization and $2^n$ count of provenance
  monomials for $\mathcal{T}_n$.
-/

public section

namespace Papers.arxiv_2108_12774

/-! ### Appendix A.1: Exponential Succinctness of ARAs (`main.tex:1233-1281`) -/

/-- Component NFA $\mathcal{A}_{i+1}$ of the succinctness ARA (`main.tex:1241-1249`), with
$3$ states $\{p, q, r\} \cong \mathrm{Fin}\, 3$, start state `0`, accepting state `2`, reading
terminal `a` twice at `i = 0` and calling component `i - 1` twice for `i > 0`. -/
@[expose] def expARAComponent {α : Type*} (a : α) (n : ℕ) (i : Fin n) :
    NFA (ARASym α i) (Fin 3) where
  step s sym :=
    match h : i.val with
    | 0 => { t | sym = Sum.inl a ∧ ((s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 2)) }
    | k + 1 =>
        let prev : { j : Fin n // j < i } :=
          ⟨⟨k, Nat.lt_of_succ_lt (h ▸ i.isLt)⟩, by change k < i.val; omega⟩
        { t | sym = Sum.inr prev ∧ ((s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 2)) }
  start := {0}
  accept := {2}

/-- The $3n$-state ARA $\mathfrak{A}_n = \{\mathcal{A}_1, \dots, \mathcal{A}_n\}$ accepting
$\{a^{2^n}\}$ (`main.tex:1241-1264`). -/
@[expose] def expARA {α : Type*} (a : α) (n : ℕ) : ARA α (Fin n) where
  Q _ := Fin 3
  fintypeQ _ := inferInstance
  aut := expARAComponent a n

/-- Exact state count of `expARA a n`: $3n$ states (`main.tex:1263`). -/
theorem expARA_size {α : Type*} (a : α) (n : ℕ) :
    (expARA a n).size = 3 * n := by
  change ∑ _ : Fin n, Fintype.card (Fin 3) = 3 * n
  simp [mul_comm]

/-- Inductive component language: $\mathcal{L}(\mathcal{A}_{i+1}) = \{a^{2^{i+1}}\}$
(`main.tex:1261-1262`). -/
theorem expARA_componentLanguage {α : Type*} (a : α) (n : ℕ) (i : Fin n) :
    (expARA a n).componentLanguage i = {List.replicate (2 ^ (i.val + 1)) a} := by
  have hfin_ne : ∀ (x y : Fin 3), x.val ≠ y.val → x ≠ y :=
    fun _ _ hne h => hne (congrArg Fin.val h)
  have hstep_0 : ∀ {hk : 0 < n} {s t : (expARA a n).Q ⟨0, hk⟩} {w : List α},
      (expARA a n).StepPath ⟨0, hk⟩ s t w →
        (s = (0 : Fin 3) ∧ t = (2 : Fin 3) → w = [a, a]) ∧
        (s = (1 : Fin 3) ∧ t = (2 : Fin 3) → w = [a]) ∧
        (s = (2 : Fin 3) ∧ t = (2 : Fin 3) → w = []) := by
    intro hk s t w hp
    induction hp with
    | nil q =>
      refine ⟨fun ⟨h1, h2⟩ => absurd (h1.symm.trans h2) (hfin_ne 0 2 (by omega)),
        fun ⟨h1, h2⟩ => absurd (h1.symm.trans h2) (hfin_ne 1 2 (by omega)), fun _ => rfl⟩
    | @char q q' q₂ b w' hs _ ih =>
      rcases hs with ⟨heq, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · injection heq with hb; subst b
        refine ⟨fun ⟨_, h2⟩ => congrArg (a :: ·) (ih.2.1 ⟨rfl, h2⟩),
          fun ⟨h, _⟩ => absurd h (hfin_ne 0 1 (by omega)),
          fun ⟨h, _⟩ => absurd h (hfin_ne 0 2 (by omega))⟩
      · injection heq with hb; subst b
        refine ⟨fun ⟨h, _⟩ => absurd h (hfin_ne 1 0 (by omega)),
          fun ⟨_, h2⟩ => congrArg (a :: ·) (ih.2.2 ⟨rfl, h2⟩),
          fun ⟨h, _⟩ => absurd h (hfin_ne 1 2 (by omega))⟩
    | call _ hs _ _ => exact absurd hs.1 (by simp)
  have hstep_succ : ∀ {k : ℕ} {hk : k + 1 < n} (hk' : k < n)
      {s t : (expARA a n).Q ⟨k + 1, hk⟩} {w : List α},
      (expARA a n).StepPath ⟨k + 1, hk⟩ s t w →
        (s = (0 : Fin 3) ∧ t = (2 : Fin 3) → ∃ u₁ u₂,
          u₁ ∈ (expARA a n).componentLanguage ⟨k, hk'⟩ ∧
          u₂ ∈ (expARA a n).componentLanguage ⟨k, hk'⟩ ∧ w = u₁ ++ u₂) ∧
        (s = (1 : Fin 3) ∧ t = (2 : Fin 3) → w ∈ (expARA a n).componentLanguage ⟨k, hk'⟩) ∧
        (s = (2 : Fin 3) ∧ t = (2 : Fin 3) → w = []) := by
    intro k hk hk' s t w hp
    induction hp with
    | nil q =>
      refine ⟨fun ⟨h1, h2⟩ => absurd (h1.symm.trans h2) (hfin_ne 0 2 (by omega)),
        fun ⟨h1, h2⟩ => absurd (h1.symm.trans h2) (hfin_ne 1 2 (by omega)), fun _ => rfl⟩
    | char hs _ => exact absurd hs.1 (by simp)
    | @call ℓ hlt q q' q₂ u w' hs hu _ ih =>
      rcases hs with ⟨heq, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · injection heq with hsub
        have hℓ : ℓ = ⟨k, hk'⟩ := congrArg Subtype.val hsub
        subst hℓ
        refine ⟨fun ⟨_, h2⟩ => ⟨u, w', hu, ih.2.1 ⟨rfl, h2⟩, rfl⟩,
          fun ⟨h, _⟩ => absurd h (hfin_ne 0 1 (by omega)),
          fun ⟨h, _⟩ => absurd h (hfin_ne 0 2 (by omega))⟩
      · injection heq with hsub
        have hℓ : ℓ = ⟨k, hk'⟩ := congrArg Subtype.val hsub
        subst hℓ
        refine ⟨fun ⟨h, _⟩ => absurd h (hfin_ne 1 0 (by omega)),
          fun ⟨_, h2⟩ => by rw [ih.2.2 ⟨rfl, h2⟩, List.append_nil]; exact hu,
          fun ⟨h, _⟩ => absurd h (hfin_ne 1 2 (by omega))⟩
  rcases i with ⟨k, hk⟩
  induction k with
  | zero =>
    ext w
    rw [ARA.mem_componentLanguage_iff]
    change (∃ q₀ ∈ _, ∃ q_end ∈ _, _) ↔ w = List.replicate (2 ^ (0 + 1)) a
    constructor
    · rintro ⟨q₀, hq₀, qf, hqf, hpath⟩
      exact (hstep_0 hpath).1 ⟨hq₀, hqf⟩
    · rintro rfl
      refine ⟨(0 : Fin 3), rfl, (2 : Fin 3), rfl, ?_⟩
      change (expARA a n).StepPath ⟨0, hk⟩ (0 : Fin 3) (2 : Fin 3) [a, a]
      exact ARA.StepPath.char (A := expARA a n) (i := ⟨0, hk⟩) (q' := (1 : Fin 3))
        ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
        (ARA.StepPath.char (A := expARA a n) (i := ⟨0, hk⟩) (q' := (2 : Fin 3))
          ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
          (ARA.StepPath.nil (A := expARA a n) (i := ⟨0, hk⟩) (2 : Fin 3)))
  | succ k ih =>
    have hk' : k < n := Nat.lt_of_succ_lt hk
    ext w
    rw [ARA.mem_componentLanguage_iff]
    change (∃ q₀ ∈ _, ∃ q_end ∈ _, _) ↔ w = List.replicate (2 ^ (k + 1 + 1)) a
    constructor
    · rintro ⟨q₀, hq₀, qf, hqf, hpath⟩
      obtain ⟨u₁, u₂, hu₁, hu₂, rfl⟩ := (hstep_succ hk' hpath).1 ⟨hq₀, hqf⟩
      rw [ih hk'] at hu₁ hu₂
      have hu₁' : u₁ = List.replicate (2 ^ (k + 1)) a := hu₁
      have hu₂' : u₂ = List.replicate (2 ^ (k + 1)) a := hu₂
      rw [hu₁', hu₂', ← List.replicate_add]
      congr 1
      have hpow : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by
        rw [Nat.pow_succ, Nat.mul_two]
      exact hpow.symm
    · rintro rfl
      refine ⟨(0 : Fin 3), rfl, (2 : Fin 3), rfl, ?_⟩
      have hlt : (⟨k, hk'⟩ : Fin n) < ⟨k + 1, hk⟩ := Nat.lt_succ_self k
      have hmem : List.replicate (2 ^ (k + 1)) a ∈ (expARA a n).componentLanguage ⟨k, hk'⟩ := by
        rw [ih hk']; rfl
      have hrep : List.replicate (2 ^ (k + 1 + 1)) a =
          List.replicate (2 ^ (k + 1)) a ++ (List.replicate (2 ^ (k + 1)) a ++ []) := by
        rw [List.append_nil, ← List.replicate_add]
        congr 1
        rw [Nat.pow_succ, Nat.mul_two]
      rw [hrep]
      exact ARA.StepPath.call (A := expARA a n) (i := ⟨k + 1, hk⟩) hlt (q' := (1 : Fin 3))
        ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩ hmem
        (ARA.StepPath.call (A := expARA a n) (i := ⟨k + 1, hk⟩) hlt (q' := (2 : Fin 3))
          ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩ hmem
          (ARA.StepPath.nil (A := expARA a n) (i := ⟨k + 1, hk⟩) (2 : Fin 3)))

/-- The $3n$-state ARA `expARA a n` (for $n \ge 1$) accepts the exact singleton language
$\{a^{2^n}\}$ (`main.tex:1263`). -/
theorem expARA_language {α : Type*} (a : α) (n : ℕ) (hn : 1 ≤ n) :
    (expARA a n).language = {List.replicate (2 ^ n) a} := by
  let top : Fin n := ⟨n - 1, by omega⟩
  have htop_max : IsMax top := fun j _ => Fin.le_def.mpr (by dsimp [top]; omega)
  have hmax_eq : ∀ i : Fin n, IsMax i → i = top := fun i hi => by
    have hle : top ≤ i := hi (Fin.le_def.mpr (by dsimp [top]; omega))
    exact Fin.ext (le_antisymm (by dsimp [top]; omega) (Fin.le_def.mp hle))
  ext w
  rw [ARA.mem_language_iff]
  change (∃ i, IsMax i ∧ w ∈ (expARA a n).componentLanguage i) ↔ w = List.replicate (2 ^ n) a
  constructor
  · rintro ⟨i, hi, hw⟩
    rw [hmax_eq i hi, expARA_componentLanguage] at hw
    have hw' : w = List.replicate (2 ^ (top.val + 1)) a := hw
    have hsub : top.val + 1 = n := by dsimp [top]; omega
    rwa [hsub] at hw'
  · rintro rfl
    refine ⟨top, htop_max, ?_⟩
    rw [expARA_componentLanguage]
    have hsub : top.val + 1 = n := by dsimp [top]; omega
    rw [hsub]; rfl

private theorem nfa_evalFrom_replicate_trace {α Q : Type*} (M : NFA α Q) (a : α) :
    ∀ (m : ℕ) {q₀ qf : Q}, qf ∈ M.evalFrom {q₀} (List.replicate m a) →
      ∃ f : Fin (m + 1) → Q, f 0 = q₀ ∧ f ⟨m, Nat.lt_succ_self m⟩ = qf ∧
        ∀ i : Fin m, f i.succ ∈ M.step (f i.castSucc) a
  | 0, q₀, qf, h => by
    simp only [List.replicate_zero, NFA.evalFrom_nil, Set.mem_singleton_iff] at h
    subst qf
    exact ⟨fun _ => q₀, rfl, rfl, fun i => Fin.elim0 i⟩
  | m + 1, q₀, qf, h => by
    rw [List.replicate_succ, NFA.evalFrom_cons, NFA.stepSet_singleton,
      NFA.mem_evalFrom_iff_exists] at h
    rcases h with ⟨q₁, hstep, hrest⟩
    obtain ⟨g, hg0, hgf, hgstep⟩ := nfa_evalFrom_replicate_trace M a m hrest
    refine ⟨Fin.cons q₀ g, rfl, hgf, fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [hg0] using hstep
    · exact hgstep j

private theorem nfa_trace_evalFrom {α Q : Type*} (M : NFA α Q) (a : α) :
    ∀ (k : ℕ) (f : Fin (k + 1) → Q),
      (∀ i : Fin k, f i.succ ∈ M.step (f i.castSucc) a) →
      f ⟨k, Nat.lt_succ_self k⟩ ∈ M.evalFrom {f 0} (List.replicate k a)
  | 0, f, _ => by simp
  | k + 1, f, hstep => by
    rw [List.replicate_succ, NFA.evalFrom_cons, NFA.stepSet_singleton,
      NFA.mem_evalFrom_iff_exists]
    refine ⟨f 1, hstep 0, ?_⟩
    exact nfa_trace_evalFrom M a k (fun j => f j.succ) (fun j => hstep j.succ)

/-- Any finite NFA accepting the singleton language $\{a^m\}$ must have at least $m + 1$ states
(pigeonhole principle on an accepting run). -/
theorem nfa_replicate_card_ge {α Q : Type*} [Fintype Q] (M : NFA α Q) (a : α) (m : ℕ)
    (hacc : M.accepts = {List.replicate m a}) :
    m + 1 ≤ Fintype.card Q := by
  have hmem : List.replicate m a ∈ M.accepts := by rw [hacc]; rfl
  rw [NFA.mem_accepts] at hmem
  rcases hmem with ⟨qf, hqf, heval⟩
  rw [NFA.mem_evalFrom_iff_exists] at heval
  rcases heval with ⟨q₀, hq₀, heval₀⟩
  obtain ⟨f, hf0, hff, hfstep⟩ := nfa_evalFrom_replicate_trace M a m heval₀
  have hno_lt : ∀ i j : Fin (m + 1), i.val < j.val → f i ≠ f j := by
    intro i j hlt hij
    let d : ℕ := j.val - i.val
    have hd_pos : 0 < d := by dsimp [d]; omega
    let m' : ℕ := m - d
    have hm'_add : m' + d = m := by dsimp [m', d]; omega
    let g : Fin (m' + 1) → Q := fun t =>
      if ht : t.val ≤ i.val then f ⟨t.val, by omega⟩
      else f ⟨t.val + d, by omega⟩
    have hg0 : g 0 = q₀ := by simp [g, hf0]
    have hgf : g ⟨m', Nat.lt_succ_self m'⟩ = qf := by
      dsimp only [g]
      split_ifs with hle
      · have hi_eq : m' = i.val := by omega
        have hj_eq : j.val = m := by omega
        have heq1 : (⟨m', by omega⟩ : Fin (m + 1)) = i := Fin.ext hi_eq
        have heq2 : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hj_eq
        rw [heq1, hij, heq2, hff]
      · have heq : (⟨m' + d, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ :=
          Fin.ext hm'_add
        rw [heq, hff]
    have hgstep : ∀ t : Fin m', g t.succ ∈ M.step (g t.castSucc) a := by
      intro t
      dsimp only [g]
      by_cases h1 : t.val < i.val
      · have hle1 : t.val ≤ i.val := Nat.le_of_lt h1
        have hle2 : t.val + 1 ≤ i.val := h1
        simp only [Fin.val_succ, Fin.val_castSucc, hle1, hle2, ↓reduceDIte]
        exact hfstep ⟨t.val, by omega⟩
      · by_cases h2 : t.val = i.val
        · have hle1 : t.val ≤ i.val := by omega
          have hle2 : ¬ (t.val + 1 ≤ i.val) := by omega
          simp only [Fin.val_succ, Fin.val_castSucc, hle1, hle2, ↓reduceDIte]
          have hfi : f ⟨t.val, by omega⟩ = f j := by
            have : (⟨t.val, by omega⟩ : Fin (m + 1)) = i := Fin.ext h2
            rw [this, hij]
          have hj_lt : j.val < m := by omega
          have hfj : (⟨t.val + 1 + d, by omega⟩ : Fin (m + 1)) =
              (⟨j.val, hj_lt⟩ : Fin m).succ := Fin.ext (by dsimp [d]; omega)
          rw [hfi, hfj]
          exact hfstep ⟨j.val, hj_lt⟩
        · have hle1 : ¬ (t.val ≤ i.val) := by omega
          have hle2 : ¬ (t.val + 1 ≤ i.val) := by omega
          simp only [Fin.val_succ, Fin.val_castSucc, hle1, hle2, ↓reduceDIte]
          have htd_lt : t.val + d < m := by omega
          have heq1 : (⟨t.val + d, by omega⟩ : Fin (m + 1)) =
              (⟨t.val + d, htd_lt⟩ : Fin m).castSucc := rfl
          have heq2 : (⟨t.val + 1 + d, by omega⟩ : Fin (m + 1)) =
              (⟨t.val + d, htd_lt⟩ : Fin m).succ := Fin.ext (by simp; omega)
          rw [heq1, heq2]
          exact hfstep ⟨t.val + d, htd_lt⟩
    have heval' := nfa_trace_evalFrom M a m' g hgstep
    rw [hg0, hgf] at heval'
    have hmem' : List.replicate m' a ∈ M.accepts := by
      rw [NFA.mem_accepts]
      exact ⟨qf, hqf, NFA.mem_evalFrom_iff_exists.mpr ⟨q₀, hq₀, heval'⟩⟩
    rw [hacc] at hmem'
    have hmem'' : List.replicate m' a = List.replicate m a := hmem'
    have hlen := congrArg List.length hmem''
    simp only [List.length_replicate] at hlen
    omega
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hno_lt i j hlt hij
    · exact hno_lt j i hgt hij.symm
  simpa using Fintype.card_le_of_injective f hinj

/-- Exponential separation (`main.tex:1238`): any finite NFA accepting $\{a^{2^n}\}$ has at least
$2^n + 1$ states (strictly more than $2^n$), while `expARA a n` accepts it with $3n$ states. -/
theorem nfa_exp_card_ge {α Q : Type*} [Fintype Q] (M : NFA α Q) (a : α) (n : ℕ)
    (hacc : M.accepts = {List.replicate (2 ^ n) a}) :
    2 ^ n + 1 ≤ Fintype.card Q :=
  nfa_replicate_card_ge M a (2 ^ n) hacc

/-! ### Appendix A.2: Exponential Provenance Blowup (Minecraft Sword $\mathcal{T}_n$) -/

/-- The four axioms of step `i` ($0 \le i < n$) in the Minecraft sword TBox $\mathcal{T}_n$
(`main.tex:1289-1293`): $A_i \sqsubseteq B_{i+1} : u_i$, $A_i \sqsubseteq C_{i+1} : w_i$,
$B_{i+1} \sqsubseteq A_{i+1} : v_i$, $C_{i+1} \sqsubseteq A_{i+1} : x_i$, with distinct concept
names $A_k = 3k$, $B_{i+1} = 3i + 1$, $C_{i+1} = 3i + 2$ and distinct provenance variables
$u_i = 4i$, $w_i = 4i + 1$, $v_i = 4i + 2$, $x_i = 4i + 3$. -/
@[expose] def minecraftSwordStep (i : ℕ) : NormTBox :=
  [ (.subConcept (some (3 * i)) (3 * i + 1), some (4 * i)),
    (.subConcept (some (3 * i)) (3 * i + 2), some (4 * i + 1)),
    (.subConcept (some (3 * i + 1)) (3 * (i + 1)), some (4 * i + 2)),
    (.subConcept (some (3 * i + 2)) (3 * (i + 1)), some (4 * i + 3)) ]

/-- The Minecraft sword TBox $\mathcal{T}_n$ (`main.tex:1289-1293`), having $4n$ normalized
concept-inclusion axioms. -/
@[expose] def minecraftSwordTBox (n : ℕ) : NormTBox :=
  (List.range n).flatMap minecraftSwordStep

theorem minecraftSwordTBox_length (n : ℕ) :
    (minecraftSwordTBox n).length = 4 * n := by
  simp [minecraftSwordTBox, minecraftSwordStep, List.length_flatMap, mul_comm]

/-- Provenance monomial for branch choice `f : Fin n → Bool` in $\mathcal{T}_n$: for each diamond
$i$, picks $\{u_i, v_i\}$ when `f i = false` and $\{w_i, x_i\}$ when `f i = true`. -/
@[expose] def minecraftSwordChoice (n : ℕ) (f : Fin n → Bool) : TrioMonomial :=
  Finset.univ.biUnion fun i : Fin n =>
    if f i then {4 * i.val + 1, 4 * i.val + 3} else {4 * i.val, 4 * i.val + 2}

/-- All $2^n$ branch-choice monomials `minecraftSwordChoice n f` are pairwise distinct. -/
theorem minecraftSwordChoice_injective (n : ℕ) :
    Function.Injective (minecraftSwordChoice n) := by
  intro f g hfg
  funext i
  have hmem : ∀ (h : Fin n → Bool), (4 * i.val) ∈ minecraftSwordChoice n h ↔ h i = false := by
    intro h
    simp only [minecraftSwordChoice, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      split_ifs at hj with htrue
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        omega
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        have hji : j = i := Fin.ext (by omega)
        subst hji
        exact Bool.eq_false_iff.mpr htrue
    · intro hfalse
      refine ⟨i, ?_⟩
      simp [hfalse]
  have heq : (f i = false) ↔ (g i = false) := by
    rw [← hmem f, ← hmem g, hfg]
  cases hf : f i <;> cases hg : g i <;> simp_all

private theorem minecraftSword_entails_choice (n : ℕ) (f : Fin n → Bool) :
    NormEntails (minecraftSwordTBox n) (.gci (.name 0) (.name (3 * n)))
      (minecraftSwordChoice n f) := by
  rw [normEntails_iff, entails_iff]
  intro I hI
  rw [I.models_iff] at hI
  rw [I.satisfies_gci_iff]
  intro d m₀ hd₀
  have hstep : ∀ k (hk : k ≤ n),
      I.evalConcept (.name (3 * k)) d
        (I.interpMon (m₀ * ⟨(Finset.univ.filter fun i : Fin n => i.val < k).biUnion fun i =>
          if f i then {4 * i.val + 1, 4 * i.val + 3} else {4 * i.val, 4 * i.val + 2}⟩)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hemp : (Finset.univ.filter fun i : Fin n => i.val < 0) = ∅ := by
        ext i; simp
      simpa [hemp, show (⟨∅⟩ : TrioMon) = 1 from rfl] using hd₀
    | succ k ih =>
      intro hk
      have hprev := ih (Nat.le_of_lt hk)
      have hmem_step : ∀ p ∈ minecraftSwordStep k,
          (p.1.toAxiom, p.2) ∈ (minecraftSwordTBox n).toTBox := by
        intro p hp
        refine List.mem_map.mpr ⟨p, ?_, rfl⟩
        rw [minecraftSwordTBox, List.mem_flatMap]
        exact ⟨k, List.mem_range.mpr hk, hp⟩
      have hsat : ∀ p ∈ minecraftSwordStep k, I.Satisfies p.1.toAxiom p.2.toTrioMon := fun p hp =>
        hI _ (hmem_step p hp)
      let S_k : Finset ℕ := (Finset.univ.filter fun i : Fin n => i.val < k).biUnion fun i =>
        if f i then {4 * i.val + 1, 4 * i.val + 3} else {4 * i.val, 4 * i.val + 2}
      let ki : Fin n := ⟨k, hk⟩
      have hfilt : (Finset.univ.filter fun i : Fin n => i.val < k + 1) =
          insert ki (Finset.univ.filter fun i : Fin n => i.val < k) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, ki]
        omega
      cases hfk : f ki with
      | false =>
        have h1 := ((I.satisfies_gci_iff _ _ _).mp
          (hsat (.subConcept (some (3 * k)) (3 * k + 1), some (4 * k))
            (by simp [minecraftSwordStep]))) d _ hprev
        have h1' := (I.evalConcept_name _ _ _).mpr ((I.evalRhs_name _ _ _).mp h1)
        have h2 := ((I.satisfies_gci_iff _ _ _).mp
          (hsat (.subConcept (some (3 * k + 1)) (3 * (k + 1)), some (4 * k + 2))
            (by simp [minecraftSwordStep]))) d _ h1'
        have h2' := (I.evalConcept_name _ _ _).mpr ((I.evalRhs_name _ _ _).mp h2)
        have hmon : m₀ * ⟨S_k⟩ * Annotation.toTrioMon (some (4 * k)) *
            Annotation.toTrioMon (some (4 * k + 2)) =
            m₀ * ⟨(Finset.univ.filter fun i : Fin n => i.val < k + 1).biUnion fun i =>
              if f i then {4 * i.val + 1, 4 * i.val + 3} else {4 * i.val, 4 * i.val + 2}⟩ := by
          apply TrioMon.ext
          rw [hfilt, Finset.biUnion_insert]
          simp only [hfk, Bool.false_eq_true, ↓reduceIte, TrioMon.mul_vars,
            Annotation.toTrioMon_some]
          ext x
          simp only [S_k, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, ki]
          tauto
        rwa [hmon] at h2'
      | true =>
        have h1 := ((I.satisfies_gci_iff _ _ _).mp
          (hsat (.subConcept (some (3 * k)) (3 * k + 2), some (4 * k + 1))
            (by simp [minecraftSwordStep]))) d _ hprev
        have h1' := (I.evalConcept_name _ _ _).mpr ((I.evalRhs_name _ _ _).mp h1)
        have h2 := ((I.satisfies_gci_iff _ _ _).mp
          (hsat (.subConcept (some (3 * k + 2)) (3 * (k + 1)), some (4 * k + 3))
            (by simp [minecraftSwordStep]))) d _ h1'
        have h2' := (I.evalConcept_name _ _ _).mpr ((I.evalRhs_name _ _ _).mp h2)
        have hmon : m₀ * ⟨S_k⟩ * Annotation.toTrioMon (some (4 * k + 1)) *
            Annotation.toTrioMon (some (4 * k + 3)) =
            m₀ * ⟨(Finset.univ.filter fun i : Fin n => i.val < k + 1).biUnion fun i =>
              if f i then {4 * i.val + 1, 4 * i.val + 3} else {4 * i.val, 4 * i.val + 2}⟩ := by
          apply TrioMon.ext
          rw [hfilt, Finset.biUnion_insert]
          simp only [hfk, ↓reduceIte, TrioMon.mul_vars, Annotation.toTrioMon_some]
          ext x
          simp only [S_k, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, ki]
          tauto
        rwa [hmon] at h2'
  have hall : (Finset.univ.filter fun i : Fin n => i.val < n) = Finset.univ := by
    ext i; simp
  have hres := hstep n le_rfl
  rw [hall] at hres
  exact (I.evalRhs_name _ _ _).mpr ((I.evalConcept_name _ _ _).mp hres)

/-- Exact provenance characterization for the Minecraft sword TBox $\mathcal{T}_n$
(`main.tex:1303-1304`): $\mathcal{T}_n \models (A_0 \sqsubseteq A_n, m)$ iff $m$ is one of the
$2^n$ branch-choice monomials `minecraftSwordChoice n f`. -/
theorem minecraftSword_entails_iff (n : ℕ) (m : TrioMonomial) :
    NormEntails (minecraftSwordTBox n) (.gci (.name 0) (.name (3 * n))) m ↔
      ∃ f : Fin n → Bool, m = minecraftSwordChoice n f := by
  constructor
  · intro hent
    let I : AnnotatedInterp.{0, 0, 0} TrioMon := {
      dom := Unit
      nonempty_dom := ⟨()⟩
      monDom := TrioMon
      interpMon := id
      interpMon_inj := Function.injective_id
      concept A _ μ :=
        (∃ k ≤ n, A = 3 * k ∧ ∃ f : Fin k → Bool, μ = ⟨minecraftSwordChoice k f⟩) ∨
        (∃ k < n, A = 3 * k + 1 ∧ ∃ f : Fin k → Bool,
          μ = ⟨minecraftSwordChoice k f⟩ * ⟨{4 * k}⟩) ∨
        (∃ k < n, A = 3 * k + 2 ∧ ∃ f : Fin k → Bool,
          μ = ⟨minecraftSwordChoice k f⟩ * ⟨{4 * k + 1}⟩)
      role _ _ _ _ := False
    }
    have hmod : I.Models Annotation.toTrioMon (minecraftSwordTBox n).toTBox := by
      rw [I.models_iff]
      intro p hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      rw [minecraftSwordTBox, List.mem_flatMap] at hq
      rcases hq with ⟨i, hi, hstep⟩
      rw [List.mem_range] at hi
      simp only [minecraftSwordStep, List.mem_cons, List.not_mem_nil, or_false] at hstep
      rcases hstep with rfl | rfl | rfl | rfl
      · rw [NormAxiom.toAxiom_subConcept, I.satisfies_gci_iff]
        intro d μ hd
        have hc := (I.evalConcept_name _ _ _).mp hd
        rw [I.evalRhs_name]
        rcases hc with ⟨k, _, hk, f, rfl⟩ | ⟨k, _, hk, _⟩ | ⟨k, _, hk, _⟩
        · have hki : k = i := by omega
          subst hki
          exact Or.inr (Or.inl ⟨k, hi, rfl, f, by
            dsimp only [I, id_eq]; apply TrioMon.ext; simp⟩)
        · omega
        · omega
      · rw [NormAxiom.toAxiom_subConcept, I.satisfies_gci_iff]
        intro d μ hd
        have hc := (I.evalConcept_name _ _ _).mp hd
        rw [I.evalRhs_name]
        rcases hc with ⟨k, _, hk, f, rfl⟩ | ⟨k, _, hk, _⟩ | ⟨k, _, hk, _⟩
        · have hki : k = i := by omega
          subst hki
          exact Or.inr (Or.inr ⟨k, hi, rfl, f, by
            dsimp only [I, id_eq]; apply TrioMon.ext; simp⟩)
        · omega
        · omega
      · rw [NormAxiom.toAxiom_subConcept, I.satisfies_gci_iff]
        intro d μ hd
        have hc := (I.evalConcept_name _ _ _).mp hd
        rw [I.evalRhs_name]
        rcases hc with ⟨k, _, hk, _⟩ | ⟨k, _, hk, f, rfl⟩ | ⟨k, _, hk, _⟩
        · omega
        · have hki : k = i := by omega
          subst hki
          refine Or.inl ⟨k + 1, hi, rfl, Fin.snoc f false, ?_⟩
          dsimp only [I, id_eq]
          apply TrioMon.ext
          simp only [TrioMon.mul_vars, Annotation.toTrioMon_some]
          ext x
          simp only [minecraftSwordChoice, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
            true_and, Finset.mem_singleton]
          constructor
          · rintro ((⟨j, hj⟩ | rfl) | rfl)
            · refine ⟨j.castSucc, ?_⟩
              simpa [Fin.snoc_castSucc] using hj
            · exact ⟨Fin.last k, by simp [Fin.snoc_last]⟩
            · exact ⟨Fin.last k, by simp [Fin.snoc_last]⟩
          · rintro ⟨j, hj⟩
            refine Fin.lastCases ?_ (fun j' => ?_) j hj
            · intro hlast
              simp only [Fin.snoc_last, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
                Finset.mem_singleton, Fin.val_last] at hlast
              rcases hlast with rfl | rfl
              · exact Or.inl (Or.inr rfl)
              · exact Or.inr rfl
            · intro hcast
              simp only [Fin.snoc_castSucc, Fin.val_castSucc] at hcast
              exact Or.inl (Or.inl ⟨j', hcast⟩)
        · omega
      · rw [NormAxiom.toAxiom_subConcept, I.satisfies_gci_iff]
        intro d μ hd
        have hc := (I.evalConcept_name _ _ _).mp hd
        rw [I.evalRhs_name]
        rcases hc with ⟨k, _, hk, _⟩ | ⟨k, _, hk, _⟩ | ⟨k, _, hk, f, rfl⟩
        · omega
        · omega
        · have hki : k = i := by omega
          subst hki
          refine Or.inl ⟨k + 1, hi, rfl, Fin.snoc f true, ?_⟩
          dsimp only [I, id_eq]
          apply TrioMon.ext
          simp only [TrioMon.mul_vars, Annotation.toTrioMon_some]
          ext x
          simp only [minecraftSwordChoice, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
            true_and, Finset.mem_singleton]
          constructor
          · rintro ((⟨j, hj⟩ | rfl) | rfl)
            · refine ⟨j.castSucc, ?_⟩
              simpa [Fin.snoc_castSucc] using hj
            · exact ⟨Fin.last k, by simp [Fin.snoc_last]⟩
            · exact ⟨Fin.last k, by simp [Fin.snoc_last]⟩
          · rintro ⟨j, hj⟩
            refine Fin.lastCases ?_ (fun j' => ?_) j hj
            · intro hlast
              simp only [Fin.snoc_last, ↓reduceIte, Finset.mem_insert,
                Finset.mem_singleton, Fin.val_last] at hlast
              rcases hlast with rfl | rfl
              · exact Or.inl (Or.inr rfl)
              · exact Or.inr rfl
            · intro hcast
              simp only [Fin.snoc_castSucc, Fin.val_castSucc] at hcast
              exact Or.inl (Or.inl ⟨j', hcast⟩)
    have hsat := (I.satisfies_gci_iff _ _ _).mp
      ((entails_iff _ _ _).mp ((normEntails_iff _ _ _).mp hent) I hmod)
    have h0 : I.evalConcept (.name 0) () (I.interpMon 1) := by
      rw [I.evalConcept_name]
      refine Or.inl ⟨0, Nat.zero_le n, rfl, Fin.elim0, ?_⟩
      dsimp only [I, id_eq]; apply TrioMon.ext; simp [minecraftSwordChoice]
    have hn := (I.evalRhs_name _ _ _).mp (hsat () 1 h0)
    rw [one_mul] at hn
    rcases hn with ⟨k, _, hk, f, hm⟩ | ⟨k, _, hk, _⟩ | ⟨k, _, hk, _⟩
    · have hkn : k = n := by omega
      subst hkn
      exact ⟨f, congrArg TrioMon.vars hm⟩
    · omega
    · omega
  · rintro ⟨f, rfl⟩
    exact minecraftSword_entails_choice n f

/-- Exact cardinality $2^n$ of the provenance polynomial for $\mathcal{T}_n \models A_0 \sqsubseteq
A_n$ (`main.tex:1304-1306`). -/
theorem minecraftSword_monomials_card (n : ℕ) :
    (Finset.univ.image (minecraftSwordChoice n)).card = 2 ^ n ∧
    ∀ m : TrioMonomial, NormEntails (minecraftSwordTBox n) (.gci (.name 0) (.name (3 * n))) m ↔
      m ∈ Finset.univ.image (minecraftSwordChoice n) := by
  refine ⟨?_, fun m => ?_⟩
  · rw [Finset.card_image_of_injective _ (minecraftSwordChoice_injective n), Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  · rw [minecraftSword_entails_iff, Finset.mem_image]
    simp [eq_comm]

/-- Exponentially many distinct Trio monomials ($2^n$) are represented by words in the
polynomial-size ARA `elhrARA (minecraftSwordTBox n) 0 (3 * n)` (`main.tex:1305-1307`). -/
theorem minecraftSword_ARA_monomials_card (n : ℕ) :
    ∀ m : TrioMonomial,
      (∃ w ∈ (elhrARA (minecraftSwordTBox n) 0 (3 * n)).language, trioRep w = m) ↔
        m ∈ Finset.univ.image (minecraftSwordChoice n) := by
  intro m
  rw [← thm_ARAcorrect (minecraftSwordTBox n) 0 (3 * n) m]
  exact (minecraftSword_monomials_card n).2 m

end Papers.arxiv_2108_12774
