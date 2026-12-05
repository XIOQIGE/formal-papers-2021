module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark de Berg, Morteza Monemizadeh, Yu
   Zhong, "$k$-Center Clustering with Outliers in the Sliding-Window Model", arXiv:2109.11853,
   https://arxiv.org/abs/2109.11853. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11853.StaticApprox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Decision Sketch, `TryToCover`, and `HandleDeparture`

Formalizes the decision sketch `Γ(t) = [τ(t), B(t), R(t), P_out(t)]`, invariants
`(Inv-1)`–`(Inv-5)`, Algorithm 1 (`TryToCover`), Lemma `le:correctness`, and departure handling
from Section 2.1 of de Berg, Monemizadeh, and Zhong, *"$k$-Center Clustering with Outliers in
the Sliding-Window Model"* (`arXiv:2109.11853`, `main.tex:471-593`).

## Main definitions

* `Papers.arxiv_2109_11853.sortDesc`, `keepNewest`: ordering timed points by decreasing arrival
  time and retaining the newest `m` points.
* `Papers.arxiv_2109_11853.DecisionSketch`, `SketchInvariants`: the decision sketch and its
  five invariants `(Inv-1)`–`(Inv-5)`.
* `Papers.arxiv_2109_11853.StaticApproxSolver`, `tryToCover`: static `c`-approximation solver
  interface and Algorithm 1 (`main.tex:528-541`).
* `Papers.arxiv_2109_11853.handleDeparture`: departure update (`main.tex:579-593`).

## Main results

* `tryToCover_correct`: Lemma `le:correctness` (`main.tex:548-553`).
* `handleDeparture_invariants`: preservation of `(Inv-1)`–`(Inv-5)` on point expiration.
* `counterexample_tryToCover_omitting_pOut`: counterexample showing Lemma `le:correctness` fails
  if Algorithm 1 line 1 omits `P_out(t)` from `S(t)` (`main.tex:532`).
-/

public section

namespace Papers.arxiv_2109_11853

/-! ### Sorting by decreasing arrival time and keeping the newest `m` points -/

/-- Sort a finite set of timed points in decreasing order of `arrTime`. -/
noncomputable def sortDesc {X : Type*} (Q : Finset (TimedPoint X)) : List (TimedPoint X) := by
  classical
  exact if hQ : Q.Nonempty then
    let hex := Finset.exists_max_image Q TimedPoint.arrTime hQ
    let q := hex.choose
    q :: sortDesc (Q.erase q)
  else
    []
termination_by Q.card
decreasing_by
  classical
  exact Finset.card_erase_lt_of_mem hex.choose_spec.1

private theorem sortDesc_spec {X : Type*} (Q : Finset (TimedPoint X)) :
    (sortDesc Q).length = Q.card ∧
      (∀ p, p ∈ sortDesc Q ↔ p ∈ Q) ∧
      (sortDesc Q).Nodup ∧
      (sortDesc Q).Pairwise fun a b ↦ b.arrTime ≤ a.arrTime := by
  classical
  induction h : Q.card using Nat.strong_induction_on generalizing Q with
  | ind n ih =>
    rw [sortDesc]
    split_ifs with hQ
    · set hex := Finset.exists_max_image Q TimedPoint.arrTime hQ
      have hmem : hex.choose ∈ Q := hex.choose_spec.1
      have hlt : (Q.erase hex.choose).card < n := h ▸ Finset.card_erase_lt_of_mem hmem
      obtain ⟨hlen, hmem_rec, hnd_rec, hpw_rec⟩ := ih _ hlt (Q.erase hex.choose) rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons, hlen]
        have := Finset.card_erase_add_one hmem
        omega
      · intro p
        simp only [List.mem_cons, hmem_rec, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨-, hpQ⟩)
          · exact hmem
          · exact hpQ
        · intro hpQ
          by_cases heq : p = hex.choose
          · exact Or.inl heq
          · exact Or.inr ⟨heq, hpQ⟩
      · rw [List.nodup_cons]
        exact ⟨by rw [hmem_rec]; exact Finset.notMem_erase _ _, hnd_rec⟩
      · rw [List.pairwise_cons]
        exact ⟨fun b hb ↦ hex.choose_spec.2 b (Finset.mem_erase.1 ((hmem_rec b).1 hb)).2, hpw_rec⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hQ
      subst hQ
      exact ⟨by simpa using h, by simp, List.nodup_nil, List.Pairwise.nil⟩

/-- Length of `sortDesc Q` equals `Q.card`. -/
theorem sortDesc_length {X : Type*} (Q : Finset (TimedPoint X)) :
    (sortDesc Q).length = Q.card :=
  (sortDesc_spec Q).1

/-- Membership in `sortDesc Q` coincides with membership in `Q`. -/
theorem mem_sortDesc {X : Type*} {Q : Finset (TimedPoint X)} {p : TimedPoint X} :
    p ∈ sortDesc Q ↔ p ∈ Q :=
  (sortDesc_spec Q).2.1 p

/-- `sortDesc Q` has no duplicate elements. -/
theorem sortDesc_nodup {X : Type*} (Q : Finset (TimedPoint X)) : (sortDesc Q).Nodup :=
  (sortDesc_spec Q).2.2.1

/-- `sortDesc Q` is nonincreasing in `arrTime`. -/
theorem sortDesc_pairwise_ge {X : Type*} (Q : Finset (TimedPoint X)) :
    (sortDesc Q).Pairwise fun a b ↦ b.arrTime ≤ a.arrTime :=
  (sortDesc_spec Q).2.2.2

/-- When `arrTime` is injective on `Q`, `sortDesc Q` is strictly decreasing in `arrTime`. -/
theorem sortDesc_pairwise_gt {X : Type*} {Q : Finset (TimedPoint X)}
    (hinj : ∀ p ∈ Q, ∀ q ∈ Q, p.arrTime = q.arrTime → p = q) :
    (sortDesc Q).Pairwise fun a b ↦ b.arrTime < a.arrTime := by
  have hge := sortDesc_pairwise_ge Q
  have hnd := sortDesc_nodup Q
  exact (hge.and hnd).imp_of_mem fun {a b} ha hb ⟨hle, hne⟩ ↦
    lt_of_le_of_ne hle fun heq ↦
      hne (hinj _ (mem_sortDesc.1 hb) _ (mem_sortDesc.1 ha) heq).symm

/-- Keep the `m` newest points (largest `arrTime`) from `S`. -/
noncomputable def keepNewest {X : Type*} (m : ℕ) (S : Finset (TimedPoint X)) :
    Finset (TimedPoint X) := by
  classical
  exact ((sortDesc S).take m).toFinset

/-- `keepNewest m S` is a subset of `S`. -/
theorem keepNewest_subset {X : Type*} (m : ℕ) (S : Finset (TimedPoint X)) :
    keepNewest m S ⊆ S := by
  classical
  intro p hp
  rw [keepNewest, List.mem_toFinset] at hp
  exact mem_sortDesc.1 (List.mem_of_mem_take hp)

/-- Cardinality of `keepNewest m S` is `min m S.card`. -/
theorem keepNewest_card {X : Type*} (m : ℕ) (S : Finset (TimedPoint X)) :
    (keepNewest m S).card = min m S.card := by
  classical
  rw [keepNewest, List.toFinset_card_of_nodup ((sortDesc_nodup S).take),
    List.length_take, sortDesc_length]

/-- Every point evicted by `keepNewest m S` is strictly older than every kept point, and the
kept set has exact size `m`. -/
theorem keepNewest_evicted_lt {X : Type*} {m : ℕ} {S : Finset (TimedPoint X)}
    (hinj : ∀ p ∈ S, ∀ q ∈ S, p.arrTime = q.arrTime → p = q)
    {p : TimedPoint X} (hpS : p ∈ S) (hp_out : p ∉ keepNewest m S) :
    (keepNewest m S).card = m ∧ ∀ q ∈ keepNewest m S, p.arrTime < q.arrTime := by
  classical
  have hgt := sortDesc_pairwise_gt hinj
  have hpL : p ∈ sortDesc S := mem_sortDesc.2 hpS
  obtain ⟨ip, hip_lt, hip_eq⟩ := List.getElem_of_mem hpL
  have hip_ge : m ≤ ip := by
    by_contra hlt
    push Not at hlt
    have : p ∈ (sortDesc S).take m := by
      rw [← hip_eq]
      have htake_lt : ip < ((sortDesc S).take m).length := by
        rw [List.length_take]
        exact Nat.lt_min.2 ⟨hlt, hip_lt⟩
      have hget : ((sortDesc S).take m)[ip]'htake_lt = (sortDesc S)[ip]'hip_lt :=
        List.getElem_take
      rw [← hget]
      exact List.getElem_mem htake_lt
    exact hp_out (by simpa [keepNewest] using this)
  have hm_le : m ≤ S.card := by
    rw [← sortDesc_length S]
    exact le_trans hip_ge (Nat.le_of_lt hip_lt)
  refine ⟨by rw [keepNewest_card, Nat.min_eq_left hm_le], fun q hq ↦ ?_⟩
  rw [keepNewest, List.mem_toFinset] at hq
  obtain ⟨iq, hiq_lt, hiq_eq⟩ := List.getElem_of_mem hq
  have hiq_m : iq < m := (Nat.lt_min.1 (by rwa [List.length_take] at hiq_lt)).1
  have hiq_S : iq < (sortDesc S).length := (Nat.lt_min.1 (by rwa [List.length_take] at hiq_lt)).2
  have hget_q : (sortDesc S)[iq]'hiq_S = q := by
    simpa [List.getElem_take] using hiq_eq
  rw [← hip_eq, ← hget_q]
  exact List.pairwise_iff_getElem.1 hgt iq ip hiq_S hip_lt (lt_of_lt_of_le hiq_m hip_ge)

/-- If `S` contains a subset `A` of size `m` whose elements all have arrival time `> t₀`, then
`keepNewest m S` also has size `m` and all its elements have arrival time `> t₀`. -/
theorem keepNewest_preserves_newer {X : Type*} {m : ℕ} {S A : Finset (TimedPoint X)} {t₀ : ℝ}
    (hinj : ∀ p ∈ S, ∀ q ∈ S, p.arrTime = q.arrTime → p = q)
    (hAS : A ⊆ S) (hA_card : A.card = m) (hA_new : ∀ q ∈ A, t₀ < q.arrTime) :
    (keepNewest m S).card = m ∧ ∀ q ∈ keepNewest m S, t₀ < q.arrTime := by
  classical
  have hm_le : m ≤ S.card := hA_card ▸ Finset.card_le_card hAS
  refine ⟨by rw [keepNewest_card, Nat.min_eq_left hm_le], fun q hq ↦ ?_⟩
  by_cases hqA : q ∈ A
  · exact hA_new q hqA
  · -- Since `|keepNewest m S| = m = |A|` and `q ∈ keepNewest m S \ A`, some `a ∈ A` is evicted.
    have hex : ∃ a ∈ A, a ∉ keepNewest m S := by
      by_contra hall
      push Not at hall
      have hsub : A ⊆ keepNewest m S := fun a ha ↦ hall a ha
      have hcard_eq : (keepNewest m S).card = A.card := by
        rw [keepNewest_card, Nat.min_eq_left hm_le, hA_card]
      have heq := Finset.eq_of_subset_of_card_le hsub hcard_eq.le
      exact hqA (heq ▸ hq)
    obtain ⟨a, haA, ha_out⟩ := hex
    have hlt := (keepNewest_evicted_lt hinj (hAS haA) ha_out).2 q hq
    exact (hA_new a haA).trans hlt

/-- `keepNewest m ∅ = ∅`. -/
theorem keepNewest_empty {X : Type*} (m : ℕ) :
    keepNewest m (∅ : Finset (TimedPoint X)) = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  exact Finset.notMem_empty p (keepNewest_subset m ∅ hp)

/-! ### Decision sketch structure and invariants (Inv-1)–(Inv-5) -/

/-- The decision sketch `Γ(t) = [τ(t), B(t), R(t), P_out(t)]` (`main.tex:487-490`). -/
@[ext]
structure DecisionSketch (X : Type*) where
  /-- Timestamp `τ(t)` guaranteeing `opt_{k,z}(P(t')) > 2 ρ` for `t ≤ t' < τ(t)`. -/
  tau : ℝ
  /-- Centers of the mini-balls `B(t)` (each of radius `ε * ρ`). -/
  centers : Finset X
  /-- Representative set `R(B)` for each mini-ball center `c ∈ centers` (`∅` outside `centers`). -/
  rep : X → Finset (TimedPoint X)
  /-- Outlier set `P_out(t)`. -/
  pOut : Finset (TimedPoint X)

/-- The union `P_in(t) := ⋃_{B ∈ B(t)} R(B)` of all representative sets (`main.tex:511`). -/
noncomputable def DecisionSketch.pIn {X : Type*} (sk : DecisionSketch X) :
    Finset (TimedPoint X) := by
  classical
  exact sk.centers.biUnion sk.rep

/-- Membership in `DecisionSketch.pIn`. -/
theorem DecisionSketch.mem_pIn {X : Type*} {sk : DecisionSketch X} {p : TimedPoint X} :
    p ∈ sk.pIn ↔ ∃ c ∈ sk.centers, p ∈ sk.rep c := by
  classical
  simp [DecisionSketch.pIn]

/-- The collection `S(t) := P_in(t) ∪ P_out(t)` of all points in the sketch (`main.tex:511-512`). -/
noncomputable def DecisionSketch.allPoints {X : Type*} (sk : DecisionSketch X) :
    Finset (TimedPoint X) := by
  classical
  exact sk.pIn ∪ sk.pOut

/-- Membership in `DecisionSketch.allPoints`. -/
theorem DecisionSketch.mem_allPoints {X : Type*} {sk : DecisionSketch X} {p : TimedPoint X} :
    p ∈ sk.allPoints ↔ p ∈ sk.pIn ∨ p ∈ sk.pOut := by
  classical
  simp [DecisionSketch.allPoints]

/-- Number of points stored in the decision sketch. -/
noncomputable def DecisionSketch.storage {X : Type*} (sk : DecisionSketch X) : ℕ :=
  sk.allPoints.card

/-- Initial empty decision sketch at time `t₀` (`main.tex:521`). -/
def emptyDecisionSketch {X : Type*} (t₀ : ℝ) : DecisionSketch X where
  tau := t₀
  centers := ∅
  rep := fun _ ↦ ∅
  pOut := ∅

/-- Invariants `(Inv-1)`–`(Inv-5)` maintained by `DecisionSketch` at time `t`
(`main.tex:493-519`). -/
structure SketchInvariants {X : Type*} [PseudoMetricSpace X]
    (stream : Finset (TimedPoint X)) (W d ρ ε c₀ : ℝ) (k z : ℕ) (t : ℝ)
    (sk : DecisionSketch X) : Prop where
  /-- (Inv-1): For every `t'` with `t ≤ t' < τ(t)`, `opt_{k,z}(P(t')) > 2 ρ`. -/
  inv1 : ∀ t', t ≤ t' → t' < sk.tau → 2 * ρ < optRadius k z (activePoints stream W t')
  /-- (Inv-2a): Every mini-ball center is the spatial location of some point in the stream. -/
  inv2_stream : ∀ c ∈ sk.centers, ∃ p ∈ stream, p.point = c
  /-- (Inv-2b): Mini-balls are well spread: `dist(c₁, c₂) > ε * ρ` for distinct centers. -/
  inv2_spread : (sk.centers : Set X).Pairwise fun c₁ c₂ ↦ ε * ρ < dist c₁ c₂
  /-- (Inv-3a): Each `R(B)` is contained in `B ∩ P(t)`. -/
  inv3_mem : ∀ c ∈ sk.centers, ∀ p ∈ sk.rep c,
    p ∈ activePoints stream W t ∧ dist p.point c ≤ ε * ρ
  /-- (Inv-3b): `rep c = ∅` for `c ∉ centers`. -/
  inv3_outside : ∀ c, c ∉ sk.centers → sk.rep c = ∅
  /-- (Inv-3c): Representative sets for distinct mini-balls are pairwise disjoint. -/
  inv3_disjoint : (sk.centers : Set X).Pairwise fun c₁ c₂ ↦ Disjoint (sk.rep c₁) (sk.rep c₂)
  /-- (Inv-3d): Each representative set contains at most `z + 1` points. -/
  inv3_card : ∀ c ∈ sk.centers, (sk.rep c).card ≤ z + 1
  /-- (Inv-3e): Outliers `P_out(t)` are active points disjoint from `P_in(t)`. -/
  inv3_pOut_sub : sk.pOut ⊆ activePoints stream W t
  /-- (Inv-3f): `P_in(t)` and `P_out(t)` are disjoint. -/
  inv3_pOut_disj : Disjoint sk.pIn sk.pOut
  /-- (Inv-4): Every discarded active point `p ∈ P(t) \ S(t)` either satisfies `t_exp(p) ≤ τ(t)`
  or lies in a full mini-ball whose representatives all arrived strictly after `p`. -/
  inv4 : ∀ p ∈ activePoints stream W t, p ∉ sk.allPoints →
    expTime W p ≤ sk.tau ∨
      ∃ c ∈ sk.centers, dist p.point c ≤ ε * ρ ∧ (sk.rep c).card = z + 1 ∧
        ∀ q ∈ sk.rep c, p.arrTime < q.arrTime
  /-- (Inv-5a): Number of mini-balls is bounded by `k * (4 * (2 * c₀ + 1) / ε) ^ d`. -/
  inv5_balls : (sk.centers.card : ℝ) ≤ (k : ℝ) * (4 * (2 * c₀ + 1) / ε) ^ d
  /-- (Inv-5b): Number of stored outliers is at most `z`. -/
  inv5_pOut : sk.pOut.card ≤ z

/-- Every stored point `S(t)` belongs to `P(t)`. -/
theorem SketchInvariants.allPoints_subset {X : Type*} [PseudoMetricSpace X]
    {stream : Finset (TimedPoint X)} {W d ρ ε c₀ : ℝ} {k z : ℕ} {t : ℝ}
    {sk : DecisionSketch X} (h : SketchInvariants stream W d ρ ε c₀ k z t sk) :
    sk.allPoints ⊆ activePoints stream W t := by
  intro p hp
  rcases DecisionSketch.mem_allPoints.1 hp with hpIn | hpOut
  · obtain ⟨c, hc, hpc⟩ := DecisionSketch.mem_pIn.1 hpIn
    exact (h.inv3_mem c hc p hpc).1
  · exact h.inv3_pOut_sub hpOut

/-- Explicit storage bound for one decision sketch:
`|S(t)| ≤ k * (z + 1) * (4 * (2 * c₀ + 1) / ε) ^ d + z` (`main.tex:481,518`). -/
theorem SketchInvariants.storage_le {X : Type*} [PseudoMetricSpace X]
    {stream : Finset (TimedPoint X)} {W d ρ ε c₀ : ℝ} {k z : ℕ} {t : ℝ}
    {sk : DecisionSketch X} (h : SketchInvariants stream W d ρ ε c₀ k z t sk) :
    (sk.storage : ℝ) ≤ (k : ℝ) * ((z : ℝ) + 1) * (4 * (2 * c₀ + 1) / ε) ^ d + (z : ℝ) := by
  classical
  have hpIn_card : sk.pIn.card ≤ sk.centers.card * (z + 1) := by
    calc sk.pIn.card ≤ ∑ c ∈ sk.centers, (sk.rep c).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ sk.centers, (z + 1) := Finset.sum_le_sum fun c hc ↦ h.inv3_card c hc
      _ = sk.centers.card * (z + 1) := by simp
  have hall_card : sk.storage ≤ sk.centers.card * (z + 1) + z := by
    calc sk.storage ≤ sk.pIn.card + sk.pOut.card := Finset.card_union_le _ _
      _ ≤ sk.centers.card * (z + 1) + z := Nat.add_le_add hpIn_card h.inv5_pOut
  have hcast : (sk.storage : ℝ) ≤ (sk.centers.card : ℝ) * ((z : ℝ) + 1) + (z : ℝ) := by
    exact_mod_cast hall_card
  have hballs := h.inv5_balls
  have hz1 : (0 : ℝ) ≤ (z : ℝ) + 1 := by positivity
  calc (sk.storage : ℝ)
      ≤ (sk.centers.card : ℝ) * ((z : ℝ) + 1) + (z : ℝ) := hcast
    _ ≤ ((k : ℝ) * (4 * (2 * c₀ + 1) / ε) ^ d) * ((z : ℝ) + 1) + (z : ℝ) := by
        nlinarith
    _ = (k : ℝ) * ((z : ℝ) + 1) * (4 * (2 * c₀ + 1) / ε) ^ d + (z : ℝ) := by ring

/-- The empty sketch satisfies `(Inv-1)`–`(Inv-5)` at any time `t₀` before any point is active
(`main.tex:521-522`). -/
theorem SketchInvariants.of_empty {X : Type*} [PseudoMetricSpace X]
    {stream : Finset (TimedPoint X)} {W d ρ ε c₀ : ℝ} {k z : ℕ} {t₀ : ℝ}
    (hempty : activePoints stream W t₀ = ∅) (hε : 0 < ε) (hc₀ : 0 ≤ c₀) :
    SketchInvariants stream W d ρ ε c₀ k z t₀ (emptyDecisionSketch t₀) where
  inv1 t' ht' hlt := absurd (lt_of_le_of_lt ht' hlt) (lt_irrefl _)
  inv2_stream _ hc := absurd hc (Finset.notMem_empty _)
  inv2_spread := by simp [emptyDecisionSketch]
  inv3_mem _ hc := absurd hc (Finset.notMem_empty _)
  inv3_outside _ _ := rfl
  inv3_disjoint := by simp [emptyDecisionSketch]
  inv3_card _ hc := absurd hc (Finset.notMem_empty _)
  inv3_pOut_sub := Finset.empty_subset _
  inv3_pOut_disj := by simp [emptyDecisionSketch, DecisionSketch.pIn]
  inv4 p hp := by simp [hempty] at hp
  inv5_balls := by
    simp only [emptyDecisionSketch, Finset.card_empty, Nat.cast_zero]
    positivity
  inv5_pOut := Nat.zero_le z

/-- When no arrival or departure occurs between `t₁` and `t₂` (`t₁ ≤ t₂` and `P(t₁) = P(t₂)`),
all five invariants persist unchanged. -/
theorem SketchInvariants.const_window {X : Type*} [PseudoMetricSpace X]
    {stream : Finset (TimedPoint X)} {W d ρ ε c₀ : ℝ} {k z : ℕ} {t₁ t₂ : ℝ}
    {sk : DecisionSketch X} (hle : t₁ ≤ t₂)
    (heq : activePoints stream W t₁ = activePoints stream W t₂)
    (h : SketchInvariants stream W d ρ ε c₀ k z t₁ sk) :
    SketchInvariants stream W d ρ ε c₀ k z t₂ sk where
  inv1 t' ht' hlt := h.inv1 t' (hle.trans ht') hlt
  inv2_stream := h.inv2_stream
  inv2_spread := h.inv2_spread
  inv3_mem := by simpa [← heq] using h.inv3_mem
  inv3_outside := h.inv3_outside
  inv3_disjoint := h.inv3_disjoint
  inv3_card := h.inv3_card
  inv3_pOut_sub := by simpa [← heq] using h.inv3_pOut_sub
  inv3_pOut_disj := h.inv3_pOut_disj
  inv4 := by simpa [← heq] using h.inv4
  inv5_balls := h.inv5_balls
  inv5_pOut := h.inv5_pOut

/-- A sketch maintaining `(Inv-1)` for `k` also satisfies `(Inv-1)` for every `1 ≤ k' ≤ k`
(`main.tex:820-828`). -/
theorem SketchInvariants.inv1_of_k_le {X : Type*} [PseudoMetricSpace X]
    {stream : Finset (TimedPoint X)} {W d ρ ε c₀ : ℝ} {k k' z : ℕ} {t : ℝ}
    {sk : DecisionSketch X} (hk' : 0 < k') (hle : k' ≤ k)
    (h : SketchInvariants stream W d ρ ε c₀ k z t sk) :
    ∀ t', t ≤ t' → t' < sk.tau → 2 * ρ < optRadius k' z (activePoints stream W t') :=
  fun t' ht' hlt ↦ lt_of_lt_of_le (h.inv1 t' ht' hlt) (optRadius_anti_k (Or.inl hk') hle)

/-! ### Algorithm 1 (`TryToCover`) and Lemma `le:correctness` -/

/-- Interface for a static `c`-approximation solver for the `(k, z)`-center problem
(`main.tex:533,919`). Setting `c = 1` represents an exact optimal solver. -/
structure StaticApproxSolver (X : Type*) [PseudoMetricSpace X] (k z : ℕ) (c : ℝ) where
  /-- Approximation factor is at least `1`. -/
  c_ge_one : 1 ≤ c
  /-- Static solver mapping a finite set `S` to `(centers, radius)`. -/
  solve : Finset (TimedPoint X) → Finset X × ℝ
  /-- Every returned solution is valid on `S`. -/
  valid : ∀ S, IsValidKCenterSolution k z S (solve S).1 (solve S).2
  /-- Returned radius is at most `c * opt_{k,z}(S)`. -/
  approx : ∀ S, (solve S).2 ≤ c * optRadius k z S

/-- In any proper metric space (e.g., any complete doubling space), an exact (`c = 1`) static
solver exists unconditionally. -/
noncomputable def exactSolverOfProper {X : Type*} [MetricSpace X] [ProperSpace X]
    (k z : ℕ) (hk : 0 < k) : StaticApproxSolver X k z 1 where
  c_ge_one := le_rfl
  solve S := ((exists_optimal_cover_of_proper (k := k) (z := z) S hk).choose, optRadius k z S)
  valid S := (exists_optimal_cover_of_proper (k := k) (z := z) S hk).choose_spec
  approx S := by simp

/-- Core ball-expansion lemma: whenever `τ(t) ≤ t`, expanding any valid `(k', z)`-solution on
`S(t)` by `2 * ε * ρ` yields a valid `(k', z)`-solution on all of `P(t)` (`main.tex:560-573`). -/
theorem cover_expand_of_tau_le {X : Type*} [PseudoMetricSpace X]
    {stream : Finset (TimedPoint X)} {W d ρ ε c₀ : ℝ} {k k' z : ℕ} {t : ℝ}
    {sk : DecisionSketch X} (hinv : SketchInvariants stream W d ρ ε c₀ k z t sk)
    (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) (htau : sk.tau ≤ t)
    {C : Finset X} {r : ℝ} (hsol : IsValidKCenterSolution k' z sk.allPoints C r) :
    IsValidKCenterSolution k' z (activePoints stream W t) C (r + 2 * ε * ρ) := by
  obtain ⟨O, hOsub, hOz, hOcov⟩ := coversWithOutliers_iff.1 hsol.covers
  refine ⟨by nlinarith [hsol.radius_nonneg], hsol.card_le,
    coversWithOutliers_iff.2 ⟨O, hOsub.trans hinv.allPoints_subset, hOz, fun p hp hpO ↦ ?_⟩⟩
  by_cases hpS : p ∈ sk.allPoints
  · obtain ⟨c, hcC, hpc⟩ := hOcov p hpS hpO
    exact ⟨c, hcC, by nlinarith⟩
  · have hexp_gt : sk.tau < expTime W p := lt_of_le_of_lt htau (mem_activePoints.1 hp).2.2
    rcases hinv.inv4 p hp hpS with hle | ⟨b, hb_mem, hpb, hfull, -⟩
    · exact absurd hexp_gt (not_lt.2 hle)
    · have hex_q : ∃ q ∈ sk.rep b, q ∉ O := by
        by_contra hall
        push Not at hall
        have hle_z : (sk.rep b).card ≤ z := (Finset.card_le_card hall).trans hOz
        omega
      obtain ⟨q, hqb, hqO⟩ := hex_q
      have hqS : q ∈ sk.allPoints :=
        DecisionSketch.mem_allPoints.2 (Or.inl (DecisionSketch.mem_pIn.2 ⟨b, hb_mem, hqb⟩))
      obtain ⟨c, hcC, hqc⟩ := hOcov q hqS hqO
      have hqb_dist : dist q.point b ≤ ε * ρ := (hinv.inv3_mem b hb_mem q hqb).2
      refine ⟨c, hcC, ?_⟩
      calc dist p.point c ≤ dist p.point q.point + dist q.point c := dist_triangle _ _ _
        _ ≤ (dist p.point b + dist b q.point) + dist q.point c :=
            add_le_add (dist_triangle _ _ _) le_rfl
        _ = (dist p.point b + dist q.point b) + dist q.point c := by rw [dist_comm b q.point]
        _ ≤ (ε * ρ + ε * ρ) + r := add_le_add (add_le_add hpb hqb_dist) hqc
        _ = r + 2 * ε * ρ := by ring

/-- Zero-radius reduction lemma: if `τ(t) ≤ t`, `S(t)` is covered with radius `0`, and
`2 * ε * ρ < Δ_min`, then the same centers cover `P(t)` with radius `0` (`main.tex:774-777`). -/
theorem cover_zero_of_tau_le {X : Type*} [PseudoMetricSpace X]
    {stream : Finset (TimedPoint X)} {W d ρ ε c₀ dmin dmax : ℝ} {k k' z : ℕ} {t : ℝ}
    {sk : DecisionSketch X} (hinv : SketchInvariants stream W d ρ ε c₀ k z t sk)
    (hsp : HasSpreadBounds stream dmin dmax) (h2ερ : 2 * ε * ρ < dmin) (htau : sk.tau ≤ t)
    {C : Finset X} (hsol : IsValidKCenterSolution k' z sk.allPoints C 0) :
    IsValidKCenterSolution k' z (activePoints stream W t) C 0 := by
  obtain ⟨O, hOsub, hOz, hOcov⟩ := coversWithOutliers_iff.1 hsol.covers
  refine ⟨le_rfl, hsol.card_le,
    coversWithOutliers_iff.2 ⟨O, hOsub.trans hinv.allPoints_subset, hOz, fun p hp hpO ↦ ?_⟩⟩
  by_cases hpS : p ∈ sk.allPoints
  · exact hOcov p hpS hpO
  · have hexp_gt : sk.tau < expTime W p := lt_of_le_of_lt htau (mem_activePoints.1 hp).2.2
    rcases hinv.inv4 p hp hpS with hle | ⟨b, hb_mem, hpb, hfull, -⟩
    · exact absurd hexp_gt (not_lt.2 hle)
    · have hex_q : ∃ q ∈ sk.rep b, q ∉ O := by
        by_contra hall
        push Not at hall
        have hle_z : (sk.rep b).card ≤ z := (Finset.card_le_card hall).trans hOz
        omega
      obtain ⟨q, hqb, hqO⟩ := hex_q
      have hqS : q ∈ sk.allPoints :=
        DecisionSketch.mem_allPoints.2 (Or.inl (DecisionSketch.mem_pIn.2 ⟨b, hb_mem, hqb⟩))
      obtain ⟨c, hcC, hqc⟩ := hOcov q hqS hqO
      have hqb_dist : dist q.point b ≤ ε * ρ := (hinv.inv3_mem b hb_mem q hqb).2
      have hpq_lt : dist p.point q.point < dmin := by
        calc dist p.point q.point ≤ dist p.point b + dist b q.point := dist_triangle _ _ _
          _ = dist p.point b + dist q.point b := by rw [dist_comm b q.point]
          _ ≤ ε * ρ + ε * ρ := add_le_add hpb hqb_dist
          _ = 2 * ε * ρ := by ring
          _ < dmin := h2ερ
      have hpq_eq : p.point = q.point := by
        by_contra hne
        exact absurd (hsp.dist_ge_dmin p (activePoints_subset stream W t hp)
          q (activePoints_subset stream W t (hinv.allPoints_subset hqS)) hne) (not_le.2 hpq_lt)
      refine ⟨c, hcC, ?_⟩
      rwa [hpq_eq]

/-- Algorithm 1 (`TryToCover`, `main.tex:528-541`), generalized to any static `c`-approximation
solver (using `S(t) = P_in(t) ∪ P_out(t)` per `(Inv-4)` at `main.tex:511`). -/
noncomputable def tryToCover {X : Type*} [PseudoMetricSpace X] {k z : ℕ} {c : ℝ}
    (solver : StaticApproxSolver X k z c) (ρ ε t : ℝ) (sk : DecisionSketch X) :
    Option (Finset X × ℝ) := by
  classical
  let res := solver.solve sk.allPoints
  exact if t < sk.tau ∨ 2 * c * ρ < res.2 then none else some (res.1, res.2 + 2 * ε * ρ)

/-- Semantic characterization of when `tryToCover` returns `some (C, r)`. -/
theorem tryToCover_eq_some_iff {X : Type*} [PseudoMetricSpace X] {k z : ℕ} {c : ℝ}
    {solver : StaticApproxSolver X k z c} {ρ ε t : ℝ} {sk : DecisionSketch X}
    {C : Finset X} {r : ℝ} :
    tryToCover solver ρ ε t sk = some (C, r) ↔
      sk.tau ≤ t ∧ (solver.solve sk.allPoints).2 ≤ 2 * c * ρ ∧
        (solver.solve sk.allPoints).1 = C ∧
        (solver.solve sk.allPoints).2 + 2 * ε * ρ = r := by
  classical
  simp only [tryToCover]
  split_ifs with hno
  · constructor
    · intro h; cases h
    · rintro ⟨htau, hrad, -, -⟩
      rcases hno with h | h <;> linarith
  · push Not at hno
    simp [hno.1, hno.2]

/-- **Lemma `le:correctness` (`main.tex:548-553`)**:
`TryToCover` either returns `none` (in which case `opt_{k',z}(P(t)) > 2 ρ`), or returns `k'`
balls of radius at most `c * opt_{k',z}(P(t)) + 2 ε ρ` covering `P(t)` except for at most `z`
outliers. Setting `k' = k` and `c = 1` recovers Lemma `le:correctness` verbatim. -/
theorem tryToCover_correct {X : Type*} [PseudoMetricSpace X]
    {stream : Finset (TimedPoint X)} {W d ρ ε c₀ c : ℝ} {k k' z : ℕ} {t : ℝ}
    {sk : DecisionSketch X} (hk' : 0 < k') (hk_le : k' ≤ k) (hρ : 0 ≤ ρ) (hε : 0 ≤ ε)
    (hinv : SketchInvariants stream W d ρ ε c₀ k z t sk)
    (solver : StaticApproxSolver X k' z c) :
    match tryToCover solver ρ ε t sk with
    | none => 2 * ρ < optRadius k' z (activePoints stream W t)
    | some (C, r) =>
        IsValidKCenterSolution k' z (activePoints stream W t) C r ∧
          r ≤ c * optRadius k' z (activePoints stream W t) + 2 * ε * ρ := by
  classical
  simp only [tryToCover]
  split_ifs with hno
  · rcases hno with htau | hrad
    · exact hinv.inv1_of_k_le hk' hk_le t le_rfl htau
    · have hopt_mono : optRadius k' z sk.allPoints ≤ optRadius k' z (activePoints stream W t) :=
        optRadius_mono_points (Or.inl hk') hinv.allPoints_subset
      have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one solver.c_ge_one
      have hmul : 2 * c * ρ < c * optRadius k' z (activePoints stream W t) := by
        calc 2 * c * ρ < (solver.solve sk.allPoints).2 := hrad
          _ ≤ c * optRadius k' z sk.allPoints := solver.approx sk.allPoints
          _ ≤ c * optRadius k' z (activePoints stream W t) :=
              mul_le_mul_of_nonneg_left hopt_mono hc_pos.le
      nlinarith
  · push Not at hno
    refine ⟨cover_expand_of_tau_le hinv hρ hε hno.1 (solver.valid sk.allPoints), ?_⟩
    have hopt_mono : optRadius k' z sk.allPoints ≤ optRadius k' z (activePoints stream W t) :=
      optRadius_mono_points (Or.inl hk') hinv.allPoints_subset
    have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one solver.c_ge_one
    have hrad : (solver.solve sk.allPoints).2 ≤ c * optRadius k' z (activePoints stream W t) :=
      (solver.approx sk.allPoints).trans (mul_le_mul_of_nonneg_left hopt_mono hc_pos.le)
    linarith

/-- Discrepancy counterexample for Algorithm 1 line 1 (`main.tex:532`): if `TryToCover` sets
`S(t) := P_in(t)` (omitting `P_out(t)`), there is a valid sketch satisfying all five invariants
`(Inv-1)`–`(Inv-5)` on `{0, 10, 100} ⊂ ℝ` (`k = 1, z = 1, ρ = 1, ε = 1/4`) for which an exact
optimal cover of `P_in(t)` expanded by `2 ε ρ` fails to cover `P(t)` with `z = 1` outlier. -/
theorem counterexample_tryToCover_omitting_pOut :
    ∃ (stream : Finset (TimedPoint ℝ)) (sk : DecisionSketch ℝ) (C : Finset ℝ),
      ValidStream stream 10 ∧
      SketchInvariants stream 10 1 1 (1 / 4) 4 1 1 5 sk ∧
      IsValidKCenterSolution 1 1 sk.pIn C (optRadius 1 1 sk.pIn) ∧
      ¬ (5 < sk.tau ∨ 2 * (1 : ℝ) < optRadius 1 1 sk.pIn) ∧
      ¬ CoversWithOutliers (activePoints stream 10 5) C
          (optRadius 1 1 sk.pIn + 2 * (1 / 4) * 1) 1 := by
  classical
  let p₁ : TimedPoint ℝ := ⟨0, 1⟩
  let p₂ : TimedPoint ℝ := ⟨10, 2⟩
  let p₃ : TimedPoint ℝ := ⟨100, 3⟩
  let stream : Finset (TimedPoint ℝ) := {p₁, p₂, p₃}
  have hne : ∀ a b : TimedPoint ℝ, a.arrTime ≠ b.arrTime → a ≠ b :=
    fun a b h heq ↦ h (congrArg TimedPoint.arrTime heq)
  have h12 : p₁ ≠ p₂ := hne _ _ (by norm_num [p₁, p₂])
  have h13 : p₁ ≠ p₃ := hne _ _ (by norm_num [p₁, p₃])
  have h23 : p₂ ≠ p₃ := hne _ _ (by norm_num [p₂, p₃])
  have hact : activePoints stream 10 5 = stream := by
    ext p
    simp only [mem_activePoints, stream, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h ↦ h.1
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, by norm_num [p₁], by linarith [expTime_sub_arrTime 10 p₁]⟩
      · exact ⟨Or.inr (Or.inl rfl), by norm_num [p₂], by linarith [expTime_sub_arrTime 10 p₂]⟩
      · exact ⟨Or.inr (Or.inr rfl), by norm_num [p₃], by linarith [expTime_sub_arrTime 10 p₃]⟩
  let sk : DecisionSketch ℝ :=
    { tau := 0
      centers := {0, 10}
      rep := fun c ↦ if c = 0 then {p₁} else if c = 10 then {p₂} else ∅
      pOut := {p₃} }
  have hpIn : sk.pIn = {p₁, p₂} := by
    ext p
    rw [DecisionSketch.mem_pIn]
    simp only [sk, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨c, rfl | rfl, hpc⟩
      · simp only [↓reduceIte, Finset.mem_singleton] at hpc; exact Or.inl hpc
      · norm_num at hpc; exact Or.inr hpc
    · rintro (rfl | rfl)
      · exact ⟨0, Or.inl rfl, by simp⟩
      · exact ⟨10, Or.inr rfl, by norm_num⟩
  have hall : sk.allPoints = stream := by
    ext p
    rw [DecisionSketch.mem_allPoints, hpIn]
    simp [sk, stream, or_assoc]
  have hopt_pIn : optRadius 1 1 sk.pIn = 0 := by
    refine le_antisymm (optRadius_le (C := {(0 : ℝ)}) ⟨le_rfl, by simp, coversWithOutliers_iff.2
      ⟨{p₂}, by rw [hpIn]; intro q hq; simp at hq; simp [hq], by simp, fun q hq hqO ↦ ?_⟩⟩)
      (optRadius_nonneg _ _ _)
    rw [hpIn] at hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq hqO
    rcases hq with rfl | rfl
    · exact ⟨0, Finset.mem_singleton_self 0, by simp [p₁]⟩
    · exact absurd rfl hqO
  refine ⟨stream, sk, {0}, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, ?_, ?_⟩
    · intro p hp q hq heq
      simp only [stream, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
        first | rfl | (norm_num [p₁, p₂, p₃] at heq)
    · intro p hp q hq heq
      have hexp := expTime_sub_arrTime 10 q
      simp only [stream, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
        (dsimp only [p₁, p₂, p₃] at heq hexp; linarith)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t' ht' hlt; linarith
    · intro c hc
      simp only [sk, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact ⟨p₁, by simp [stream], rfl⟩
      · exact ⟨p₂, by simp [stream], rfl⟩
    · intro c₁ hc₁ c₂ hc₂ hne_c
      simp only [sk, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hc₁ hc₂
      rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
      · exact absurd rfl hne_c
      · norm_num [Real.dist_eq]
      · norm_num [Real.dist_eq]
      · exact absurd rfl hne_c
    · intro c hc p hp
      simp only [sk, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · simp only [sk, ↓reduceIte, Finset.mem_singleton] at hp
        subst hp
        exact ⟨by rw [hact]; simp [stream], by norm_num [p₁]⟩
      · have h10 : (10 : ℝ) ≠ 0 := by norm_num
        simp only [sk, h10, ↓reduceIte, Finset.mem_singleton] at hp
        subst hp
        exact ⟨by rw [hact]; simp [stream], by norm_num [p₂]⟩
    · intro c hc
      simp only [sk, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      simp [sk, hc.1, hc.2]
    · intro c₁ hc₁ c₂ hc₂ hne_c
      simp only [sk, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hc₁ hc₂
      rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
      · exact absurd rfl hne_c
      · simp [sk, h12]
      · simp [sk, h12.symm]
      · exact absurd rfl hne_c
    · intro c hc
      simp only [sk, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> simp [sk]
    · intro p hp
      simp only [sk, Finset.mem_singleton] at hp
      rw [hp, hact]
      simp [stream]
    · rw [hpIn]
      simp [sk, h13.symm, h23.symm]
    · intro p hp hp_not
      rw [hact] at hp
      rw [hall] at hp_not
      exact absurd hp hp_not
    · have hcard : sk.centers.card ≤ 2 := Finset.card_le_two
      have hcardR : (sk.centers.card : ℝ) ≤ 2 := by exact_mod_cast hcard
      norm_num
      linarith
    · simp [sk]
  · rw [hopt_pIn]
    refine ⟨le_rfl, by simp, coversWithOutliers_iff.2 ⟨{p₂}, ?_, by simp, fun q hq hqO ↦ ?_⟩⟩
    · rw [hpIn]; intro q hq; simp at hq; simp [hq]
    · rw [hpIn] at hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq hqO
      rcases hq with rfl | rfl
      · exact ⟨0, Finset.mem_singleton_self 0, by simp [p₁]⟩
      · exact absurd rfl hqO
  · rw [hopt_pIn]
    norm_num [sk]
  · rw [hact, hopt_pIn, coversWithOutliers_iff]
    rintro ⟨O, -, hOz, hcov⟩
    have h23_sub : ({p₂, p₃} : Finset (TimedPoint ℝ)) ⊆ O := by
      intro q hq
      by_contra hqO
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · obtain ⟨c, hc, hdist⟩ := hcov p₂ (by simp [stream]) hqO
        simp only [Finset.mem_singleton] at hc
        rw [hc] at hdist
        norm_num [p₂, Real.dist_eq] at hdist
      · obtain ⟨c, hc, hdist⟩ := hcov p₃ (by simp [stream]) hqO
        simp only [Finset.mem_singleton] at hc
        rw [hc] at hdist
        norm_num [p₃, Real.dist_eq] at hdist
    have hcard2 : ({p₂, p₃} : Finset (TimedPoint ℝ)).card = 2 := Finset.card_pair h23
    have := hcard2 ▸ Finset.card_le_card h23_sub
    omega

/-! ### Handling departures (`main.tex:579-593`) -/

/-- Delete an expired point `p_exp` from the decision sketch, removing any mini-ball whose
representative set becomes empty (`main.tex:581-584`). -/
noncomputable def handleDeparture {X : Type*} (sk : DecisionSketch X)
    (p_exp : TimedPoint X) : DecisionSketch X := by
  classical
  let rep' : X → Finset (TimedPoint X) := fun c ↦ (sk.rep c).erase p_exp
  let centers' : Finset X := sk.centers.filter fun c ↦ (rep' c).Nonempty
  exact
    { tau := sk.tau
      centers := centers'
      rep := fun c ↦ if c ∈ centers' then rep' c else ∅
      pOut := sk.pOut.erase p_exp }

/-- Invariant preservation upon point departure (`main.tex:586-593`). -/
theorem handleDeparture_invariants {X : Type*} [PseudoMetricSpace X]
    {stream : Finset (TimedPoint X)} {W d ρ ε c₀ : ℝ} {k z : ℕ} {t_prev : ℝ}
    {sk : DecisionSketch X} {p_exp : TimedPoint X}
    (ht_lt : t_prev < expTime W p_exp)
    (hact_eq : ∀ p, p ∈ activePoints stream W (expTime W p_exp) ↔
      p ∈ activePoints stream W t_prev ∧ p ≠ p_exp)
    (hinv : SketchInvariants stream W d ρ ε c₀ k z t_prev sk) :
    SketchInvariants stream W d ρ ε c₀ k z (expTime W p_exp) (handleDeparture sk p_exp) := by
  classical
  set sk' := handleDeparture sk p_exp
  have hcenters_sub : sk'.centers ⊆ sk.centers := Finset.filter_subset _ _
  have hrep_eq : ∀ c ∈ sk'.centers, sk'.rep c = (sk.rep c).erase p_exp := by
    intro c hc
    have hc' : c ∈ sk.centers ∧ ((sk.rep c).erase p_exp).Nonempty := by
      simpa [sk', handleDeparture] using hc
    simp [sk', handleDeparture, hc'.1, hc'.2]
  have hpIn_sub : sk'.pIn ⊆ sk.pIn := by
    intro p hp
    obtain ⟨c, hc, hpc⟩ := DecisionSketch.mem_pIn.1 hp
    rw [hrep_eq c hc, Finset.mem_erase] at hpc
    exact DecisionSketch.mem_pIn.2 ⟨c, hcenters_sub hc, hpc.2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (Inv-1)
    intro t' ht' hlt
    exact hinv.inv1 t' (ht_lt.le.trans ht') hlt
  · -- (Inv-2a)
    intro c hc
    exact hinv.inv2_stream c (hcenters_sub hc)
  · -- (Inv-2b)
    exact hinv.inv2_spread.mono (Finset.coe_subset.2 hcenters_sub)
  · -- (Inv-3a)
    intro c hc p hp
    rw [hrep_eq c hc, Finset.mem_erase] at hp
    have hmem := hinv.inv3_mem c (hcenters_sub hc) p hp.2
    exact ⟨(hact_eq p).2 ⟨hmem.1, hp.1⟩, hmem.2⟩
  · -- (Inv-3b)
    intro c hc
    have hnot : ¬ (c ∈ sk.centers ∧ ((sk.rep c).erase p_exp).Nonempty) := by
      simpa [sk', handleDeparture] using hc
    simp [sk', handleDeparture, hnot]
  · -- (Inv-3c)
    intro c₁ hc₁ c₂ hc₂ hne
    rw [hrep_eq c₁ hc₁, hrep_eq c₂ hc₂]
    exact (hinv.inv3_disjoint (hcenters_sub hc₁) (hcenters_sub hc₂) hne).mono
      (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  · -- (Inv-3d)
    intro c hc
    rw [hrep_eq c hc]
    exact (Finset.card_erase_le).trans (hinv.inv3_card c (hcenters_sub hc))
  · -- (Inv-3e)
    intro p hp
    simp only [sk', handleDeparture, Finset.mem_erase] at hp
    exact (hact_eq p).2 ⟨hinv.inv3_pOut_sub hp.2, hp.1⟩
  · -- (Inv-3f)
    exact hinv.inv3_pOut_disj.mono hpIn_sub (Finset.erase_subset _ _)
  · -- (Inv-4)
    intro p hp hp_not
    have hp_prev : p ∈ activePoints stream W t_prev := ((hact_eq p).1 hp).1
    have hp_ne : p ≠ p_exp := ((hact_eq p).1 hp).2
    have hp_not_prev : p ∉ sk.allPoints := by
      intro hp_in
      apply hp_not
      rcases DecisionSketch.mem_allPoints.1 hp_in with hpIn | hpOut
      · obtain ⟨c, hc, hpc⟩ := DecisionSketch.mem_pIn.1 hpIn
        have hpc' : p ∈ (sk.rep c).erase p_exp := Finset.mem_erase.2 ⟨hp_ne, hpc⟩
        have hc' : c ∈ sk'.centers := Finset.mem_filter.2 ⟨hc, ⟨p, hpc'⟩⟩
        exact DecisionSketch.mem_allPoints.2
          (Or.inl (DecisionSketch.mem_pIn.2 ⟨c, hc', by rwa [hrep_eq c hc']⟩))
      · exact DecisionSketch.mem_allPoints.2 (Or.inr (Finset.mem_erase.2 ⟨hp_ne, hpOut⟩))
    rcases hinv.inv4 p hp_prev hp_not_prev with htau | ⟨c, hc, hdist, hfull, hnewer⟩
    · exact Or.inl htau
    · have hp_arr_gt : p_exp.arrTime < p.arrTime := by
        have hlt := (mem_activePoints.1 hp).2.2
        have h1 := expTime_sub_arrTime W p
        have h2 := expTime_sub_arrTime W p_exp
        linarith
      have hp_exp_not_rep : p_exp ∉ sk.rep c := fun hmem ↦
        lt_irrefl p_exp.arrTime (hp_arr_gt.trans (hnewer p_exp hmem))
      have herase_eq : (sk.rep c).erase p_exp = sk.rep c :=
        Finset.erase_eq_of_notMem hp_exp_not_rep
      have hne_rep : ((sk.rep c).erase p_exp).Nonempty := by
        rw [herase_eq, ← Finset.card_pos, hfull]
        exact Nat.succ_pos z
      have hc' : c ∈ sk'.centers := Finset.mem_filter.2 ⟨hc, hne_rep⟩
      have hrep_same : sk'.rep c = sk.rep c := by rw [hrep_eq c hc', herase_eq]
      exact Or.inr ⟨c, hc', hdist, by rwa [hrep_same], by simpa [hrep_same] using hnewer⟩
  · -- (Inv-5a)
    exact (by exact_mod_cast Finset.card_le_card hcenters_sub :
      (sk'.centers.card : ℝ) ≤ (sk.centers.card : ℝ)).trans hinv.inv5_balls
  · -- (Inv-5b)
    exact Finset.card_erase_le.trans hinv.inv5_pOut

end Papers.arxiv_2109_11853
