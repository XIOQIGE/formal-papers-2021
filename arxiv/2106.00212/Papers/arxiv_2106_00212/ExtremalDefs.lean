module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenhua Lyu, "A note on extremal digraphs
   containing at most $t$ walks of length $k$ with the same endpoints", arXiv:2106.00212,
   https://arxiv.org/abs/2106.00212, DOI: https://doi.org/10.1007/s00373-021-02449-9. Original
   paper copyright (c) 2022 Zhenhua Lyu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00212.Defs
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Tournament
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-!
# Transitive Tournaments, Balanced Blow-Ups, Thresholds, and Conjecture (`arXiv:2106.00212`)

This module develops transitive tournaments, the extremal threshold `z(t)` together with its lower
bound `4 ≤ z(t)`, balanced blow-ups of transitive tournaments with their Turán arc count, the
extremal conjecture at `t`, and the quadratic threshold `⌈√(2t + 9/4) + 1/2⌉`.

## Main declarations

- `IsTransTournament`, `IsTransThresholdFor`, `walkTransThreshold`,
  `four_le_of_isTransThresholdFor`: transitive tournaments, threshold `z(t)`, and the
  universal lower bound `4 ≤ z(t)`
- `IsBalancedBlowupTT`, `turanDigraph`, `WalkExtremalConjectureAt`,
  `WalkExtremalConjecture`: balanced blow-ups of transitive tournaments, Turán arc-count
  identification, and the paper's extremal conjecture
- `aHalf`, `aHalf_le_iff`, `three_mul_clog_le_max`: the quadratic
  threshold `⌈√(2t + 9/4) + 1/2⌉` and its arithmetic properties

## Source correspondence

- `main.tex`:
  - Section 1 (``, lines 78–99): `IsTransTournament`,
    `IsTransThresholdFor`, `walkTransThreshold`, `IsBalancedBlowupTT`,
    `WalkExtremalConjectureAt`, `WalkExtremalConjecture`, `aHalf`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_00212

open Finset Function Digraph

section TransitiveTournamentsAndThreshold

/-- A digraph `D` is a transitive tournament if it is a tournament whose adjacency relation is
transitive. -/
def IsTransTournament {V : Type*} (D : Digraph V) : Prop :=
  D.IsTournament ∧ IsTrans V D.Adj

/-- Definitional unfolding of `IsTransTournament`. -/
lemma isTransTournament_def {V : Type*} (D : Digraph V) :
    IsTransTournament D = (D.IsTournament ∧ IsTrans V D.Adj) := rfl

/-- Characterization of `IsTransTournament`. -/
@[grind =] theorem isTransTournament_iff {V : Type*} {D : Digraph V} :
    IsTransTournament D ↔ D.IsTournament ∧ IsTrans V D.Adj := .rfl

/-- Characterization of `IsTransTournament` via acyclicity. -/
theorem isTransTournament_iff_isTournament_and_isAcyclic {V : Type*} {D : Digraph V} :
    IsTransTournament D ↔ D.IsTournament ∧ D.IsAcyclic :=
  ⟨fun h ↦ ⟨h.1, h.1.isTrans_iff_irrefl_transGen.mp h.2⟩,
    fun h ↦ ⟨h.1, h.1.isTrans_iff_irrefl_transGen.mpr h.2⟩⟩

/-- Every transitive tournament on a finite vertex type `V` has `(Fintype.card V).choose 2` arcs. -/
theorem IsTransTournament.arcCount_eq_choose_two {V : Type*} [Fintype V] {D : Digraph V}
    (h : IsTransTournament D) : D.arcCount = (Fintype.card V).choose 2 :=
  h.1.arcCount_eq_choose_two

/-- Arc reversal preserves and reflects `IsTransTournament`. -/
@[simp] theorem isTransTournament_reverse_iff {V : Type*} {D : Digraph V} :
    IsTransTournament D.reverse ↔ IsTransTournament D := by
  rw [isTransTournament_iff, isTransTournament_iff, isTournament_reverse_iff]
  refine and_congr_right' ⟨fun h ↦ ⟨fun u v w huv hvw ↦ h.trans w v u hvw huv⟩,
    fun h ↦ ⟨fun u v w huv hvw ↦ h.trans w v u hvw huv⟩⟩

private lemma isTransTournament_of_iso {V W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (h : IsTransTournament D) : IsTransTournament E := by
  refine ⟨φ.isTournament_iff.mp h.1, ⟨fun x y z hxy hyz ↦ ?_⟩⟩
  exact φ.symm.map_rel_iff.mp
    (h.2.trans _ _ _ (φ.symm.map_rel_iff.mpr hxy) (φ.symm.map_rel_iff.mpr hyz))

/-- Digraph isomorphisms preserve and reflect `IsTransTournament`. -/
theorem Iso.isTransTournament_iff {V W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    IsTransTournament D ↔ IsTransTournament E :=
  ⟨isTransTournament_of_iso φ, isTransTournament_of_iso φ.symm⟩

/-- `ofLinearOrder l` is a transitive tournament on `V`. -/
theorem isTransTournament_ofLinearOrder {V : Type*} (l : LinearOrder V) :
    IsTransTournament (ofLinearOrder l) :=
  ⟨isTournament_ofLinearOrder l, isTrans_ofLinearOrder l⟩

/-- Any transitive tournament on a finite vertex type `V` admits at most one directed walk of
length `k` between any endpoints whenever `Fintype.card V - 1 ≤ k`, and hence is
`\mathscr{F}_{k, m}`-free for all `2 ≤ m`. -/
theorem IsTransTournament.isWalkFamilyFree_of_sub_one_le {V : Type*} [Fintype V] {D : Digraph V}
    (hD : IsTransTournament D) {k m : ℕ} (hk : Fintype.card V - 1 ≤ k) (hm : 2 ≤ m) :
    IsWalkFamilyFree D k m := by
  have hacyc : D.IsAcyclic := (isTransTournament_iff_isTournament_and_isAcyclic.mp hD).2
  obtain ⟨σ, hσ⟩ := isAcyclic_iff_exists_equiv_fin.mp hacyc
  rw [isWalkFamilyFree_iff_not_exists_fin_seq]
  rintro ⟨u, v, w, hinj, hcond⟩
  have h01 : (Fin.mk 0 (by omega : 0 < m)) ≠ ⟨1, by omega⟩ := by simp
  have hneq := hinj.ne h01
  have hmono : ∀ (j : Fin m) (i : ℕ) (hi : i < k + 1),
      (σ (w j 0)).val + i ≤ (σ (w j ⟨i, hi⟩)).val := by
    intro j i
    induction i with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have hr' : r < k := by omega
      have hstep := hσ ((hcond j).2.2 ⟨r, hr'⟩)
      have ih_r := ih (by omega)
      change (σ (w j ⟨r, by omega⟩)).val < (σ (w j ⟨r + 1, hr⟩)).val at hstep
      omega
  have hle_end : (σ u).val + k ≤ (σ v).val := by
    have hm0 := hmono ⟨0, by omega⟩ k (Nat.lt_succ_self k)
    have hfirst : w ⟨0, by omega⟩ 0 = u := (hcond ⟨0, by omega⟩).1
    have hlast : w ⟨0, by omega⟩ ⟨k, Nat.lt_succ_self k⟩ = v := (hcond ⟨0, by omega⟩).2.1
    rwa [hfirst, hlast] at hm0
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · apply hneq; ext i
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    exact (hcond ⟨0, by omega⟩).1.trans (hcond ⟨1, by omega⟩).1.symm
  · have hcard : 2 ≤ Fintype.card V := by
      have hv_lt := (σ v).isLt
      omega
    have hk_eq : k = Fintype.card V - 1 := by
      have hv_lt := (σ v).isLt
      omega
    have hu0 : (σ u).val = 0 := by have := (σ v).isLt; omega
    have hidx : ∀ (j : Fin m) (i : Fin (k + 1)), (σ (w j i)).val = i.val := by
      intro j i
      have h1 := hmono j i.val i.isLt
      have h1' : (σ (w j 0)).val + i.val ≤ (σ (w j i)).val := by simpa only [Fin.eta] using h1
      have hrev : ∀ r : ℕ, (hr : i.val + r ≤ k) →
          (σ (w j i)).val + r ≤ (σ (w j ⟨i.val + r, by omega⟩)).val := by
        intro r
        induction r with
        | zero => intro _; simp
        | succ r' ihr =>
          intro hr'
          have hstep := hσ ((hcond j).2.2 ⟨i.val + r', by omega⟩)
          have ihr' := ihr (by omega)
          have hsucc : (⟨i.val + r', by omega⟩ : Fin k).succ =
              ⟨i.val + (r' + 1), by omega⟩ := Fin.ext (Nat.add_assoc _ _ _)
          have hcast : (⟨i.val + r', by omega⟩ : Fin k).castSucc =
              ⟨i.val + r', by omega⟩ := rfl
          change (σ (w j (⟨i.val + r', by omega⟩ : Fin k).castSucc)).val <
            (σ (w j (⟨i.val + r', by omega⟩ : Fin k).succ)).val at hstep
          rw [hcast, hsucc] at hstep
          omega
      have h2 := hrev (k - i.val) (by omega)
      have hlast_idx : (⟨i.val + (k - i.val), by omega⟩ : Fin (k + 1)) = Fin.last k := by
        ext; simp; omega
      rw [hlast_idx, (hcond j).2.1] at h2
      rw [(hcond j).1, hu0] at h1'
      have hv_lt := (σ v).isLt
      omega
    apply hneq
    ext i
    apply σ.injective
    apply Fin.ext
    rw [hidx ⟨0, by omega⟩ i, hidx ⟨1, by omega⟩ i]

/-- A threshold `z : ℕ` satisfies `IsTransThresholdFor t z` if for all `n, k : ℕ` with
`z ≤ n - 1 ≤ k`, the `\mathscr{F}_{k, t+1}`-extremal digraphs of order `n` are precisely the
transitive tournaments. -/
def IsTransThresholdFor (t z : ℕ) : Prop :=
  ∀ ⦃n k : ℕ⦄, z ≤ n - 1 → n - 1 ≤ k →
    ∀ {V : Type} [Fintype V], Fintype.card V = n →
      ∀ D : Digraph V, IsWalkExtremal D k (t + 1) ↔ IsTransTournament D

/-- Definitional unfolding of `IsTransThresholdFor`. -/
lemma isTransThresholdFor_def (t z : ℕ) :
    IsTransThresholdFor t z =
      ∀ ⦃n k : ℕ⦄, z ≤ n - 1 → n - 1 ≤ k →
        ∀ {V : Type} [Fintype V], Fintype.card V = n →
          ∀ D : Digraph V, IsWalkExtremal D k (t + 1) ↔ IsTransTournament D := rfl

/-- Transfer `IsTransThresholdFor` to any finite vertex type in any universe `Type*`. -/
theorem IsTransThresholdFor.apply {t z : ℕ} (hz : IsTransThresholdFor t z) {n k : ℕ}
    (hn : z ≤ n - 1) (hk : n - 1 ≤ k) {V : Type*} [Fintype V] (hcard : Fintype.card V = n)
    (D : Digraph V) : IsWalkExtremal D k (t + 1) ↔ IsTransTournament D := by
  let e : V ≃ Fin n := (Fintype.equivFinOfCardEq hcard)
  let E : Digraph (Fin n) := ⟨fun a b ↦ D.Adj (e.symm a) (e.symm b)⟩
  let φ : D.Iso E := ⟨e, fun {u v} ↦ by simp [E]⟩
  rw [Iso.isWalkExtremal_iff φ, Iso.isTransTournament_iff φ]
  exact hz hn hk (Fintype.card_fin n) E

/-- Upward monotonicity of `IsTransThresholdFor` in `z`. -/
theorem IsTransThresholdFor.mono {t z₁ z₂ : ℕ} (hle : z₁ ≤ z₂) (hz : IsTransThresholdFor t z₁) :
    IsTransThresholdFor t z₂ :=
  fun _ _ hn hk _ _ hcard D ↦ hz (hle.trans hn) hk hcard D

/-- The extremal threshold `z(t)`: the smallest `z : ℕ` such that for all `k ≥ n - 1 ≥ z`,
`EX(n, \mathscr{F}_{k, t+1})` consists precisely of the transitive tournaments of order `n`. -/
noncomputable def walkTransThreshold (t : ℕ) : ℕ :=
  sInf {z : ℕ | IsTransThresholdFor t z}

/-- Definitional unfolding of `walkTransThreshold`. -/
lemma walkTransThreshold_def (t : ℕ) :
    walkTransThreshold t = sInf {z : ℕ | IsTransThresholdFor t z} := rfl

/-- If `IsTransThresholdFor t z₀` holds for some `z₀`, then `walkTransThreshold t` itself
satisfies `IsTransThresholdFor t (walkTransThreshold t)`. -/
theorem isTransThresholdFor_walkTransThreshold {t z₀ : ℕ} (hz₀ : IsTransThresholdFor t z₀) :
    IsTransThresholdFor t (walkTransThreshold t) := by
  rw [walkTransThreshold_def]
  exact Nat.sInf_mem (s := {z : ℕ | IsTransThresholdFor t z}) ⟨z₀, hz₀⟩

/-- `walkTransThreshold t ≤ z` whenever `IsTransThresholdFor t z` holds. -/
theorem walkTransThreshold_le_of_isTransThresholdFor {t z : ℕ} (hz : IsTransThresholdFor t z) :
    walkTransThreshold t ≤ z := by
  rw [walkTransThreshold_def]
  exact Nat.sInf_le hz

private def c3SinkDigraph : Digraph (Fin 4) where
  Adj u v := (u.1 < 3 ∧ v.1 < 3 ∧ v.1 = (u.1 + 1) % 3) ∨ (u.1 < 3 ∧ v.1 = 3)

private instance instDecidableRelC3SinkDigraph : DecidableRel c3SinkDigraph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private lemma c3SinkDigraph_arcCount : c3SinkDigraph.arcCount = 6 := by
  rw [arcCount_eq_card_filter]
  decide

private lemma c3SinkDigraph_not_isTransTournament : ¬ IsTransTournament c3SinkDigraph := by
  intro h
  have h01 : c3SinkDigraph.Adj 0 1 := .inl (by decide)
  have h12 : c3SinkDigraph.Adj 1 2 := .inl (by decide)
  have h02 : c3SinkDigraph.Adj 0 2 := h.2.trans 0 1 2 h01 h12
  exact absurd h02 (by decide)

private lemma c3SinkDigraph_isWalkFamilyFree {k t : ℕ} (ht : 1 ≤ t) :
    IsWalkFamilyFree c3SinkDigraph k (t + 1) := by
  rw [isWalkFamilyFree_iff_not_exists_fin_seq]
  rintro ⟨u, v, w, hinj, hcond⟩
  have h01 : (Fin.mk 0 (by omega : 0 < t + 1)) ≠ ⟨1, by omega⟩ := by simp
  have hneq := hinj.ne h01
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · apply hneq; funext i
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    exact (hcond ⟨0, by omega⟩).1.trans (hcond ⟨1, by omega⟩).1.symm
  · have hstep : ∀ (j : Fin (t + 1)) (i : ℕ) (hi : i < k),
        (w j ⟨i, by omega⟩).1 < 3 ∧ (w j ⟨i, by omega⟩).1 = (u.1 + i) % 3 := by
      intro j i
      induction i with
      | zero =>
        intro _
        have h0 : w j ⟨0, by omega⟩ = u := (hcond j).1
        rw [h0]
        have hu_lt : u.1 < 3 := by
          have hadj := (hcond j).2.2 ⟨0, hk⟩
          change c3SinkDigraph.Adj (w j 0) (w j ⟨1, by omega⟩) at hadj
          rw [(hcond j).1] at hadj
          rcases hadj with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
        exact ⟨hu_lt, by simp [Nat.mod_eq_of_lt hu_lt]⟩
      | succ r ih =>
        intro hr
        obtain ⟨hr_lt3, hr_eq⟩ := ih (by omega)
        have hadj := (hcond j).2.2 ⟨r, by omega⟩
        change c3SinkDigraph.Adj (w j ⟨r, by omega⟩) (w j ⟨r + 1, by omega⟩) at hadj
        have hnot3 : (w j ⟨r + 1, by omega⟩).1 ≠ 3 := by
          intro h3
          have hadj2 := (hcond j).2.2 ⟨r + 1, hr⟩
          change c3SinkDigraph.Adj (w j ⟨r + 1, by omega⟩) (w j ⟨r + 2, by omega⟩) at hadj2
          rcases hadj2 with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> omega
        rcases hadj with ⟨_, hlt3, hmod⟩ | ⟨_, h3⟩
        · exact ⟨hlt3, by rw [hmod, hr_eq, Nat.mod_add_mod, add_assoc]⟩
        · exact (hnot3 h3).elim
    apply hneq; ext i
    by_cases hik : i.val < k
    · rw [(hstep ⟨0, by omega⟩ i.val hik).2, (hstep ⟨1, by omega⟩ i.val hik).2]
    · have hik_eq : i = Fin.last k := Fin.ext (by have := i.isLt; simp; omega)
      rw [hik_eq, (hcond ⟨0, by omega⟩).2.1, (hcond ⟨1, by omega⟩).2.1]

/-- For every `t ≥ 1`, any transitive threshold `z` for `\mathscr{F}_{k, t+1}` must satisfy
`4 ≤ z`. -/
theorem four_le_of_isTransThresholdFor {t z : ℕ} (ht : 1 ≤ t) (hz : IsTransThresholdFor t z) :
    4 ≤ z := by
  by_contra hlt
  have hz3 : z ≤ 3 := by omega
  have htrans4 := hz (n := 4) (k := 4) (by omega) (by omega) (Fintype.card_fin 4)
  by_cases hex : walkExtremalNumber 4 4 (t + 1) = 6
  · have hExt : IsWalkExtremal c3SinkDigraph 4 (t + 1) :=
      ⟨c3SinkDigraph_isWalkFamilyFree ht, by simp [c3SinkDigraph_arcCount, hex]⟩
    exact c3SinkDigraph_not_isTransTournament ((htrans4 c3SinkDigraph).mp hExt)
  · let T4 : Digraph (Fin 4) := ofLinearOrder inferInstance
    have hTT : IsTransTournament T4 := isTransTournament_ofLinearOrder inferInstance
    have hExt : IsWalkExtremal T4 4 (t + 1) := (htrans4 T4).mpr hTT
    have harc : T4.arcCount = 6 := by rw [hTT.arcCount_eq_choose_two]; decide
    have heq := hExt.2
    rw [Fintype.card_fin, harc] at heq
    exact hex heq.symm

end TransitiveTournamentsAndThreshold

section BalancedBlowupsAndConjecture

/-- A digraph `D` on `V` is a balanced blow-up of the transitive tournament of order `k` if its
vertices partition into `k` finite independent parts whose sizes differ by at most `1`, with all
arcs directed strictly from lower-indexed parts to higher-indexed parts. -/
def IsBalancedBlowupTT {V : Type*} (D : Digraph V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k,
    (∀ i : Fin k, ({v : V | c v = i}).Finite) ∧
    (∀ i j : Fin k, ({v : V | c v = i}).ncard ≤ ({v : V | c v = j}).ncard + 1) ∧
    (∀ u v : V, D.Adj u v ↔ c u < c v)

/-- Definitional unfolding of `IsBalancedBlowupTT`. -/
lemma isBalancedBlowupTT_def {V : Type*} (D : Digraph V) (k : ℕ) :
    IsBalancedBlowupTT D k =
      ∃ c : V → Fin k,
        (∀ i : Fin k, ({v : V | c v = i}).Finite) ∧
        (∀ i j : Fin k, ({v : V | c v = i}).ncard ≤ ({v : V | c v = j}).ncard + 1) ∧
        (∀ u v : V, D.Adj u v ↔ c u < c v) := rfl

/-- Characterization of `IsBalancedBlowupTT`. -/
@[grind =] theorem isBalancedBlowupTT_iff {V : Type*} {D : Digraph V} {k : ℕ} :
    IsBalancedBlowupTT D k ↔
      ∃ c : V → Fin k,
        (∀ i : Fin k, ({v : V | c v = i}).Finite) ∧
        (∀ i j : Fin k, ({v : V | c v = i}).ncard ≤ ({v : V | c v = j}).ncard + 1) ∧
        (∀ u v : V, D.Adj u v ↔ c u < c v) := .rfl

/-- Canonical Turán digraph on `Fin n` with `k` parts ordered by `i % k`. -/
def turanDigraph (n k : ℕ) : Digraph (Fin n) where
  Adj u v := u.val % k < v.val % k

/-- Definitional unfolding of `turanDigraph`. -/
lemma turanDigraph_def (n k : ℕ) :
    turanDigraph n k = ⟨fun u v ↦ u.val % k < v.val % k⟩ := rfl

/-- Adjacency characterization for `turanDigraph`. -/
@[simp, grind =] theorem turanDigraph_adj (n k : ℕ) (u v : Fin n) :
    (turanDigraph n k).Adj u v ↔ u.val % k < v.val % k := .rfl

/-- Decidability of adjacency in the canonical Turán digraph `turanDigraph n k`. -/
instance instDecidableRelTuranDigraph (n k : ℕ) : DecidableRel (turanDigraph n k).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ < _))

private lemma card_mod_fiber (n k : ℕ) (hk : 0 < k) (j : Fin k) :
    #{x : Fin n | x.val % k = j.val} = if j.val < n % k then n / k + 1 else n / k := by
  let q := n / k
  let r := n % k
  have hdiv : k * q + r = n := Nat.div_add_mod n k
  have hrk : r < k := Nat.mod_lt n hk
  have hjk : j.val < k := j.isLt
  let m := if j.val < r then q + 1 else q
  change #{x : Fin n | x.val % k = j.val} = m
  refine (Finset.card_bij
    (s := Finset.univ.filter fun x : Fin n ↦ x.val % k = j.val)
    (t := (Finset.univ : Finset (Fin m)))
    (fun (x : Fin n) hx ↦ (⟨x.val / k, by
      have hmod : x.val % k = j.val := (mem_filter.mp hx).2
      have hdivx : k * (x.val / k) + j.val = x.val := by
        rw [← hmod]; exact Nat.div_add_mod x.val k
      have hxlt : x.val < k * q + r := hdiv.symm ▸ x.isLt
      dsimp only [m]
      split_ifs with hjr
      · nlinarith
      · nlinarith⟩ : Fin m))
    (fun _ _ ↦ mem_univ _)
    (fun x₁ hx₁ x₂ hx₂ h ↦ by
      have hm₁ : x₁.val % k = j.val := (mem_filter.mp hx₁).2
      have hm₂ : x₂.val % k = j.val := (mem_filter.mp hx₂).2
      have hd : x₁.val / k = x₂.val / k := congrArg Fin.val h
      apply Fin.ext
      calc
        x₁.val = k * (x₁.val / k) + x₁.val % k := (Nat.div_add_mod _ _).symm
        _ = k * (x₂.val / k) + x₂.val % k := by rw [hd, hm₁, hm₂]
        _ = x₂.val := Nat.div_add_mod _ _)
    (fun (t : Fin m) _ ↦ by
      have ht_bound : k * t.val + j.val < n := by
        have htlt := t.isLt
        dsimp only [m] at htlt
        split_ifs at htlt with hjr
        · nlinarith
        · have hr_le : r ≤ j.val := Nat.le_of_not_lt hjr
          have hq1 : t.val + 1 ≤ q := htlt
          nlinarith
      refine ⟨⟨k * t.val + j.val, ht_bound⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      · ext; simp only [Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, add_zero])).trans
    (Finset.card_fin m)

/-- Whenever `0 < k`, `turanDigraph n k` is a balanced blow-up of the transitive tournament of
order `k`. -/
theorem isBalancedBlowupTT_turanDigraph (n : ℕ) {k : ℕ} (hk : 0 < k) :
    IsBalancedBlowupTT (turanDigraph n k) k := by
  classical
  refine ⟨fun u ↦ ⟨u.val % k, Nat.mod_lt _ hk⟩, fun _ ↦ Set.toFinite _, ?_, fun u v ↦ .rfl⟩
  intro i j
  have hcard (a : Fin k) : ({v : Fin n | (⟨v.val % k, Nat.mod_lt _ hk⟩ : Fin k) = a}).ncard =
      #{v : Fin n | v.val % k = a.val} := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext v
    simp [Fin.ext_iff]
  rw [hcard i, hcard j, card_mod_fiber n k hk i, card_mod_fiber n k hk j]
  split_ifs <;> omega

/-- Arc reversal preserves and reflects `IsBalancedBlowupTT`. -/
@[simp] theorem isBalancedBlowupTT_reverse_iff {V : Type*} {D : Digraph V} {k : ℕ} :
    IsBalancedBlowupTT D.reverse k ↔ IsBalancedBlowupTT D k := by
  have hle : ∀ E : Digraph V, IsBalancedBlowupTT E k → IsBalancedBlowupTT E.reverse k := by
    rintro E ⟨c, hfin, hbal, hadj⟩
    have hset (i : Fin k) : {v : V | (Fin.rev ∘ c) v = i} = {v : V | c v = Fin.rev i} := by
      ext v; exact Fin.rev_eq_iff
    refine ⟨Fin.rev ∘ c, fun i ↦ (hset i) ▸ hfin i.rev, fun i j ↦ ?_, fun u v ↦ ?_⟩
    · rw [hset i, hset j]
      exact hbal i.rev j.rev
    · rw [reverse_adj, hadj]
      exact Fin.rev_lt_rev.symm
  exact ⟨fun h ↦ by simpa [reverse_reverse] using hle D.reverse h, hle D⟩

private lemma isBalancedBlowupTT_of_iso {A B : Type*} {DA : Digraph A}
    {DB : Digraph B} (ψ : DA.Iso DB) {k : ℕ} (h : IsBalancedBlowupTT DA k) :
    IsBalancedBlowupTT DB k := by
  obtain ⟨c, hfin, hbal, hadj⟩ := h
  have hset (a : Fin k) : {b : B | (c ∘ ψ.symm) b = a} = ψ '' {v : A | c v = a} := by
    ext b
    refine ⟨fun hb ↦ ⟨ψ.symm b, hb, ψ.apply_symm_apply b⟩, ?_⟩
    rintro ⟨v, hv, rfl⟩
    simpa using hv
  refine ⟨c ∘ ψ.symm, fun i ↦ (hset i) ▸ (hfin i).image ψ, fun i j ↦ ?_, fun x y ↦ ?_⟩
  · rw [hset i, hset j, Set.ncard_image_of_injective _ ψ.injective,
      Set.ncard_image_of_injective _ ψ.injective]
    exact hbal i j
  · rw [← ψ.symm.map_rel_iff]
    exact hadj _ _

/-- Digraph isomorphisms preserve and reflect `IsBalancedBlowupTT`. -/
theorem Iso.isBalancedBlowupTT_iff {V W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {k : ℕ} :
    IsBalancedBlowupTT D k ↔ IsBalancedBlowupTT E k :=
  ⟨isBalancedBlowupTT_of_iso φ, isBalancedBlowupTT_of_iso φ.symm⟩

/-- Every balanced blow-up of the transitive tournament of order `k` contains no directed walk of
length `k`, and hence is `\mathscr{F}_{k, m}`-free for every `1 ≤ m`. -/
theorem IsBalancedBlowupTT.isWalkFamilyFree {V : Type*} {D : Digraph V} {k m : ℕ}
    (hD : IsBalancedBlowupTT D k) (hm : 1 ≤ m) : IsWalkFamilyFree D k m := by
  obtain ⟨c, -, -, hadj⟩ := hD
  rw [isWalkFamilyFree_iff_not_exists_fin_seq]
  rintro ⟨u, v, w, -, hcond⟩
  have hmono : ∀ (i : ℕ) (hi : i < k + 1),
      i ≤ (c (w ⟨0, hm⟩ ⟨i, hi⟩)).val := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ r ih =>
      intro hr
      have hstep := (hadj _ _).mp ((hcond ⟨0, hm⟩).2.2 ⟨r, by omega⟩)
      have ih_r := ih (by omega)
      change (c (w ⟨0, hm⟩ ⟨r, by omega⟩)).val < (c (w ⟨0, hm⟩ ⟨r + 1, hr⟩)).val at hstep
      omega
  have hk_le := hmono k (Nat.lt_succ_self k)
  have hk_lt := (c (w ⟨0, hm⟩ ⟨k, Nat.lt_succ_self k⟩)).isLt
  omega

/-- The underlying simple graph of a balanced blow-up of order `n` with `k` parts is isomorphic to
`SimpleGraph.turanGraph n k`. -/
theorem IsBalancedBlowupTT.nonempty_iso_turanGraph {V : Type*} [Fintype V] {D : Digraph V}
    {k : ℕ} (hD : IsBalancedBlowupTT D k) :
    Nonempty (D.toSimpleGraphInclusive ≃g SimpleGraph.turanGraph (Fintype.card V) k) := by
  classical
  obtain ⟨c, -, hbal, hadj⟩ := hD
  let n := Fintype.card V
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hEmpty : IsEmpty V := ⟨fun v ↦ (c v).elim0⟩
    exact ⟨{ toEquiv := Fintype.equivFin V
             map_rel_iff' := fun {u _} ↦ hEmpty.elim u }⟩
  · let s : Fin k → ℕ := fun i ↦ #{v : V | c v = i}
    have hs_eq (i : Fin k) : s i = ({v : V | c v = i}).ncard := by
      dsimp only [s]
      rw [← Set.ncard_coe_finset]
      congr 1; ext; simp
    have hs_bal : ∀ i j : Fin k, s i ≤ s j + 1 := fun i j ↦ by
      rw [hs_eq i, hs_eq j]; exact hbal i j
    have hs_sum : ∑ i : Fin k, s i = n := by
      dsimp only [s, n]
      exact (Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ)
        (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _).symm
    let q := n / k
    let r := n % k
    have hdiv : k * q + r = n := Nat.div_add_mod n k
    have hrk : r < k := Nat.mod_lt n hk
    have hs_range : ∀ i : Fin k, s i = q ∨ s i = q + 1 := by
      intro i
      by_contra hnot
      rcases lt_or_gt_of_ne (by tauto : s i ≠ q) with hlt | hgt
      · have hall : ∀ j : Fin k, s j ≤ q := fun j ↦ by have := hs_bal j i; omega
        have hsum_lt : ∑ j : Fin k, s j < k * q := by
          have h1 : ∑ j : Fin k, s j < ∑ _ : Fin k, q :=
            Finset.sum_lt_sum (fun j _ ↦ hall j) ⟨i, mem_univ i, hlt⟩
          simpa using h1
        omega
      · have hge : q + 2 ≤ s i := by omega
        have hall : ∀ j : Fin k, q + 1 ≤ s j := fun j ↦ by have := hs_bal i j; omega
        have hsum_gt : k * (q + 1) ≤ ∑ j : Fin k, s j := by
          have h1 : ∑ _ : Fin k, (q + 1) ≤ ∑ j : Fin k, s j :=
            Finset.sum_le_sum fun j _ ↦ hall j
          simpa using h1
        nlinarith
    let R : Finset (Fin k) := Finset.univ.filter fun i ↦ s i = q + 1
    let R' : Finset (Fin k) := Finset.univ.filter fun j ↦ j.val < r
    have hR_card : #R = r := by
      have hsum_R : ∑ i : Fin k, s i = ∑ _i ∈ R, (q + 1) + ∑ _i ∈ Rᶜ, q := by
        rw [← Finset.sum_add_sum_compl R]
        congr 1
        · exact Finset.sum_congr rfl fun i hi ↦ (mem_filter.mp hi).2
        · exact Finset.sum_congr rfl fun i hi ↦ by
            have hne : s i ≠ q + 1 := fun heq ↦
              (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _, heq⟩)
            exact (hs_range i).resolve_right hne
      simp only [Finset.sum_const, smul_eq_mul, Finset.card_compl, Fintype.card_fin] at hsum_R
      have hR_le : #R ≤ k := by simpa using Finset.card_le_univ R
      have hk_mul : #R * (q + 1) + (k - #R) * q = #R + k * q := by
        zify [hR_le]; ring
      omega
    have hR'_card : #R' = r :=
      (Finset.card_bij (t := (Finset.univ : Finset (Fin r)))
        (fun (j : Fin k) hj ↦ (⟨j.val, (mem_filter.mp hj).2⟩ : Fin r))
        (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (congrArg (@Fin.val r) h))
        (fun (a : Fin r) _ ↦ ⟨⟨a.val, a.isLt.trans hrk⟩, mem_filter.mpr ⟨mem_univ _, a.isLt⟩,
          rfl⟩)).trans (Finset.card_fin r)
    let eR : {i : Fin k // i ∈ R} ≃ {j : Fin k // j ∈ R'} :=
      Fintype.equivOfCardEq (by simp [hR_card, hR'_card])
    let eRc : {i : Fin k // i ∉ R} ≃ {j : Fin k // j ∉ R'} :=
      Fintype.equivOfCardEq (by
        simp only [Fintype.card_subtype]
        have h1 : #R + #{i : Fin k | i ∉ R} = k := by
          simpa [Fintype.card_fin] using
            Finset.card_filter_add_card_filter_not (fun i : Fin k ↦ i ∈ R) (s := Finset.univ)
        have h2 : #R' + #{j : Fin k | j ∉ R'} = k := by
          simpa [Fintype.card_fin] using
            Finset.card_filter_add_card_filter_not (fun j : Fin k ↦ j ∈ R') (s := Finset.univ)
        omega)
    let σ : Fin k ≃ Fin k :=
      (Equiv.sumCompl (· ∈ R)).symm.trans ((Equiv.sumCongr eR eRc).trans (Equiv.sumCompl (· ∈ R')))
    have hσ_mem : ∀ i : Fin k, (σ i).val < r ↔ s i = q + 1 := by
      intro i
      have hiff : σ i ∈ R' ↔ i ∈ R := by
        by_cases hi : i ∈ R
        · have h1 : σ i = (eR ⟨i, hi⟩).1 := by simp [σ, hi]
          rw [h1]
          exact iff_of_true (eR ⟨i, hi⟩).2 hi
        · have h1 : σ i = (eRc ⟨i, hi⟩).1 := by simp [σ, hi]
          rw [h1]
          exact iff_of_false (eRc ⟨i, hi⟩).2 hi
      simpa [R', R] using hiff
    have hfib_card (i : Fin k) :
        Fintype.card {v : V // c v = i} = Fintype.card {x : Fin n // x.val % k = (σ i).val} := by
      simp only [Fintype.card_subtype]
      rw [show (#{v : V | c v = i}) = s i from rfl, card_mod_fiber n k hk (σ i)]
      by_cases hsi : s i = q + 1
      · have hlt : (σ i).val < n % k := (hσ_mem i).mpr hsi
        simp [hlt, hsi, q]
      · have hnot : ¬ (σ i).val < n % k := by
          change ¬ (σ i).val < r
          rw [hσ_mem i]; exact hsi
        simp [hnot, (hs_range i).resolve_right hsi, q]
    let eFib : ∀ i : Fin k, {v : V // c v = i} ≃ {x : Fin n // x.val % k = (σ i).val} :=
      fun i ↦ Fintype.equivOfCardEq (hfib_card i)
    let eFibMod : (Σ i : Fin k, {x : Fin n // x.val % k = (σ i).val}) ≃
        (Σ j : Fin k, {x : Fin n // (⟨x.val % k, Nat.mod_lt _ hk⟩ : Fin k) = j}) :=
      { toFun := fun ⟨i, x⟩ ↦ ⟨σ i, ⟨x.1, Fin.ext x.2⟩⟩
        invFun := fun ⟨j, x⟩ ↦ ⟨σ.symm j, ⟨x.1, by
          have hx : (⟨x.1.val % k, Nat.mod_lt _ hk⟩ : Fin k) = j := x.2
          simpa using congrArg Fin.val hx⟩⟩
        left_inv := fun ⟨i, x⟩ ↦
          Sigma.ext (by simp) ((Subtype.heq_iff_coe_eq (fun _ ↦ by simp)).mpr rfl)
        right_inv := fun ⟨j, x⟩ ↦
          Sigma.ext (by simp) ((Subtype.heq_iff_coe_eq (fun _ ↦ by
            simp [Fin.ext_iff])).mpr rfl) }
    let eMod : (Σ i : Fin k, {x : Fin n // x.val % k = (σ i).val}) ≃ Fin n :=
      eFibMod.trans (Equiv.sigmaFiberEquiv fun x : Fin n ↦ (⟨x.val % k, Nat.mod_lt _ hk⟩ : Fin k))
    have heMod_apply : ∀ (i : Fin k) (x : {x : Fin n // x.val % k = (σ i).val}),
        eMod ⟨i, x⟩ = x.1 := fun _ _ ↦ rfl
    let φ : V ≃ Fin n :=
      (Equiv.sigmaFiberEquiv c).symm.trans ((Equiv.sigmaCongrRight eFib).trans eMod)
    have hφ_mod : ∀ v : V, (φ v).val % k = (σ (c v)).val := by
      intro v
      have h1 : (Equiv.sigmaFiberEquiv c).symm v = ⟨c v, ⟨v, rfl⟩⟩ := rfl
      simp only [φ, Equiv.trans_apply, h1, Equiv.sigmaCongrRight_apply, heMod_apply]
      exact (eFib (c v) ⟨v, rfl⟩).2
    refine ⟨{ toEquiv := φ, map_rel_iff' := fun {u v} ↦ ?_ }⟩
    simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, SimpleGraph.turanGraph_adj,
      hadj, hφ_mod]
    constructor
    · intro hne
      have hcne : c u ≠ c v := fun heq ↦ hne (congrArg (Fin.val ∘ σ) heq)
      rcases lt_or_gt_of_ne hcne with hlt | hgt
      · exact ⟨fun heq ↦ hcne (congrArg c heq), .inl hlt⟩
      · exact ⟨fun heq ↦ hcne (congrArg c heq), .inr hgt⟩
    · rintro ⟨_, hlt | hgt⟩ hmod
      · exact lt_irrefl _ (lt_of_lt_of_eq hlt (by have := σ.injective (Fin.ext hmod); rw [this]))
      · exact lt_irrefl _ (lt_of_lt_of_eq hgt (by have := σ.injective (Fin.ext hmod); rw [this]))

/-- Every balanced blow-up of `TT_k` on `n` vertices has `SimpleGraph.turanNumber n k` arcs. -/
theorem IsBalancedBlowupTT.arcCount_eq_turanNumber {V : Type*} [Fintype V] {D : Digraph V}
    {k : ℕ} (hD : IsBalancedBlowupTT D k) :
    D.arcCount = SimpleGraph.turanNumber (Fintype.card V) k := by
  classical
  have hcopy := hD
  obtain ⟨c, -, -, hadj⟩ := hD
  have horient : D.IsOrientationOf D.toSimpleGraphInclusive := by
    rw [isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext u v
      simp only [inf_adj, reverse_adj, bot_adj, iff_false, not_and, hadj]
      exact lt_asymm
    · ext u v
      simp only [sup_adj, reverse_adj, SimpleGraph.toDigraph_adj, toSimpleGraphInclusive,
        SimpleGraph.fromRel_adj, hadj]
      refine ⟨fun h ↦ h.elim (fun huv ↦ ⟨fun heq ↦ lt_irrefl _ (heq ▸ huv), .inl huv⟩)
          (fun hvu ↦ ⟨fun heq ↦ lt_irrefl _ (heq ▸ hvu), .inr hvu⟩), ?_⟩
      rintro ⟨_, h | h⟩
      exacts [.inl h, .inr h]
  obtain ⟨ψ⟩ := hcopy.nonempty_iso_turanGraph
  rw [horient.arcCount_eq_card_edgeFinset, ψ.card_edgeFinset_eq]

/-- Every balanced blow-up of `TT_k` (`0 < k`, `1 ≤ m`) satisfies `IsWalkExtremal D k m` whenever
`walkExtremalNumber (Fintype.card V) k m ≤ SimpleGraph.turanNumber (Fintype.card V) k`. -/
theorem IsBalancedBlowupTT.isWalkExtremal_of_le {V : Type*} [Fintype V] {D : Digraph V}
    {k m : ℕ} (hD : IsBalancedBlowupTT D k) (hm : 1 ≤ m)
    (hle : walkExtremalNumber (Fintype.card V) k m ≤
      SimpleGraph.turanNumber (Fintype.card V) k) :
    IsWalkExtremal D k m :=
  ⟨hD.isWalkFamilyFree hm, le_antisymm (arcCount_le_walkExtremalNumber (hD.isWalkFamilyFree hm))
    (hle.trans hD.arcCount_eq_turanNumber.symm.le)⟩

/-- Lower bound on `walkExtremalNumber n k m`:
`SimpleGraph.turanNumber n k ≤ walkExtremalNumber n k m` for all `0 < k` and `1 ≤ m`. -/
theorem turanNumber_le_walkExtremalNumber (n : ℕ) {k m : ℕ} (hk : 0 < k) (hm : 1 ≤ m) :
    SimpleGraph.turanNumber n k ≤ walkExtremalNumber n k m := by
  have hbal := isBalancedBlowupTT_turanDigraph n hk
  have harc := hbal.arcCount_eq_turanNumber
  rw [Fintype.card_fin] at harc
  rw [← harc]
  simpa [Fintype.card_fin] using arcCount_le_walkExtremalNumber (hbal.isWalkFamilyFree hm)

/-- Non-uniqueness witness showing `IsBalancedBlowupTT` is strictly broader than isomorphism to
`turanDigraph n k`: reversing `turanDigraph 3 2` yields a balanced blow-up of `TT_2` on `Fin 3`
that is not isomorphic to `turanDigraph 3 2` (it has a vertex of outdegree `2`, whereas every
vertex of `turanDigraph 3 2` has outdegree at most `1`). -/
theorem exists_isBalancedBlowupTT_not_iso_turanDigraph :
    ∃ D : Digraph (Fin 3), IsBalancedBlowupTT D 2 ∧ IsEmpty (D.Iso (turanDigraph 3 2)) := by
  refine ⟨(turanDigraph 3 2).reverse,
    isBalancedBlowupTT_reverse_iff.mpr (isBalancedBlowupTT_turanDigraph 3 (by decide)),
    ⟨fun φ ↦ ?_⟩⟩
  have h1_out : (turanDigraph 3 2).reverse.outDegree 1 = 2 := by
    rw [outDegree_reverse, inDegree_eq_card_filter]; decide
  have hall_out : ∀ w : Fin 3, (turanDigraph 3 2).outDegree w ≤ 1 := by
    intro w; rw [outDegree_eq_card_filter]; fin_cases w <;> decide
  have heq := φ.outDegree_eq 1
  have hle := hall_out (φ 1)
  omega

/-- Large-order balanced blow-up statement at fixed `t`: for every `k ≥ z(t)`, there exists `N`
such that for all `n ≥ N`, `EX(n, \mathscr{F}_{k, t+1})` consists precisely of the balanced
blow-ups of `TT_k`. -/
def WalkExtremalConjectureAt (t : ℕ) : Prop :=
  ∀ ⦃k : ℕ⦄, walkTransThreshold t ≤ k →
    ∃ N : ℕ, ∀ ⦃n : ℕ⦄, N ≤ n →
      ∀ {V : Type} [Fintype V], Fintype.card V = n →
        ∀ D : Digraph V, IsWalkExtremal D k (t + 1) ↔ IsBalancedBlowupTT D k

/-- Definitional unfolding of `WalkExtremalConjectureAt`. -/
lemma walkExtremalConjectureAt_def (t : ℕ) :
    WalkExtremalConjectureAt t =
      ∀ ⦃k : ℕ⦄, walkTransThreshold t ≤ k →
        ∃ N : ℕ, ∀ ⦃n : ℕ⦄, N ≤ n →
          ∀ {V : Type} [Fintype V], Fintype.card V = n →
            ∀ D : Digraph V, IsWalkExtremal D k (t + 1) ↔ IsBalancedBlowupTT D k := rfl

/-- Universal large-order balanced blow-up statement: `WalkExtremalConjectureAt t` holds for all
positive integers `t`. -/
def WalkExtremalConjecture : Prop :=
  ∀ ⦃t : ℕ⦄, 1 ≤ t → WalkExtremalConjectureAt t

/-- Definitional unfolding of `WalkExtremalConjecture`. -/
lemma walkExtremalConjecture_def :
    WalkExtremalConjecture = ∀ ⦃t : ℕ⦄, 1 ≤ t → WalkExtremalConjectureAt t := rfl

end BalancedBlowupsAndConjecture

section QuadraticThreshold

/-- The threshold `⌈√(2t + 9/4) + 1/2⌉` governing the tournament reduction. -/
noncomputable def aHalf (t : ℕ) : ℕ :=
  Nat.ceil (Real.sqrt (2 * (t : ℝ) + 9 / 4) + 1 / 2)

/-- Definitional unfolding of `aHalf`. -/
lemma aHalf_def (t : ℕ) :
    aHalf t = Nat.ceil (Real.sqrt (2 * (t : ℝ) + 9 / 4) + 1 / 2) := rfl

/-- Exact quadratic characterization of `aHalf t`: for `1 ≤ c`,
`aHalf t ≤ c ↔ 2 * (t + 1) ≤ c * (c - 1)`. -/
theorem aHalf_le_iff {t c : ℕ} (hc : 1 ≤ c) :
    aHalf t ≤ c ↔ 2 * (t + 1) ≤ c * (c - 1) := by
  rw [aHalf_def, Nat.ceil_le]
  have hc_real : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hy_nonneg : 0 ≤ (c : ℝ) - 1 / 2 := by linarith
  have h1 : Real.sqrt (2 * (t : ℝ) + 9 / 4) + 1 / 2 ≤ c ↔
      Real.sqrt (2 * (t : ℝ) + 9 / 4) ≤ (c : ℝ) - 1 / 2 := by
    constructor <;> intro h <;> linarith
  rw [h1, Real.sqrt_le_iff]
  have hsq : 2 * (t : ℝ) + 9 / 4 ≤ ((c : ℝ) - 1 / 2) ^ 2 ↔
      (2 * (t + 1) : ℕ) ≤ (c * (c - 1) : ℕ) := by
    have hc_sub : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
      rw [Nat.cast_sub hc, Nat.cast_one]
    have hnat : ((2 * (t + 1) : ℕ) : ℝ) ≤ ((c * (c - 1) : ℕ) : ℝ) ↔
        2 * (t + 1) ≤ c * (c - 1) := Nat.cast_le
    rw [← hnat]
    push_cast [hc_sub]
    rw [sub_sq]
    constructor <;> intro h <;> linarith
  exact ⟨fun h ↦ hsq.mp h.2, fun h ↦ ⟨hy_nonneg, hsq.mpr h⟩⟩

/-- For all `t : ℕ`, `2 * (t + 1) ≤ aHalf t * (aHalf t - 1)`. -/
theorem two_mul_add_one_le_aHalf_mul_pred (t : ℕ) :
    2 * (t + 1) ≤ aHalf t * (aHalf t - 1) := by
  have ha1 : 1 ≤ aHalf t := by
    rw [aHalf_def]
    exact Nat.ceil_pos.mpr (by positivity)
  exact (aHalf_le_iff ha1).mp le_rfl

/-- For `1 ≤ t`, `3 ≤ aHalf t`. -/
theorem three_le_aHalf {t : ℕ} (ht : 1 ≤ t) : 3 ≤ aHalf t := by
  by_contra hlt
  have hle2 : aHalf t ≤ 2 := by omega
  have h2 := two_mul_add_one_le_aHalf_mul_pred t
  have hmul : aHalf t * (aHalf t - 1) ≤ 2 := by
    rcases Nat.le_or_eq_of_le_succ (show aHalf t ≤ 2 from hle2) with h1 | h2'
    · have : aHalf t - 1 ≤ 1 := by omega
      nlinarith
    · rw [h2']
  omega

/-- Arithmetic inequality connecting `Nat.clog 2 (t + 1)` with `max (2 * t + 1) (2 * aHalf t + 3)`
for `1 ≤ t`. -/
theorem three_mul_clog_le_max {t : ℕ} (ht : 1 ≤ t) :
    3 * Nat.clog 2 (t + 1) ≤ max (2 * t + 1) (2 * aHalf t + 3) := by
  by_cases ht3 : t ≤ 3
  · have ha := three_le_aHalf ht
    have hclog : Nat.clog 2 (t + 1) ≤ 2 := Nat.clog_le_of_le_pow (by omega)
    omega
  · have hq_bound : ∀ q : ℕ, 3 ≤ q → 3 * q + 3 ≤ 2 * 2 ^ q := by
      intro q hq
      induction q, hq using Nat.le_induction with
      | base => norm_num
      | succ m hm ih => rw [pow_succ]; omega
    have hq3 : 3 ≤ (2 * t + 1) / 3 := by omega
    have h2q := hq_bound ((2 * t + 1) / 3) hq3
    have hpow : t + 1 ≤ 2 ^ ((2 * t + 1) / 3) := by omega
    have hclog := Nat.clog_le_of_le_pow hpow
    omega

end QuadraticThreshold

end Papers.arxiv_2106_00212
