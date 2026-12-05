module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "A Simple
   Algorithm for Graph Reconstruction", arXiv:2112.04549, https://arxiv.org/abs/2112.04549, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2021.68. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04549.Exploration
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sequential Conditional Dispensable-Edge Tail Bounds

Formalizes the sequential conditional probability bound on the number of dispensable edges
exposed in the first `f` steps of the deterministic BFS configuration-model exploration
(`main.tex:531-540`):

* `prob_dispCount_ge_le`: binomial domination `P[dispCount(f) ≥ g] ≤ C(f, g) * (2 * f / n) ^ g`
  via induction on remaining exposure steps, `card_perfectMatching_fixing_arcs`, and Pascal's
  identity.
* `prob_dispCount_ge_le_exp`: Stirling-free exponential tail
  `P[dispCount(f) ≥ g] ≤ (2 * e * f ^ 2 / (g * n)) ^ g`.
-/

public section

open Finset
open scoped Nat

namespace Papers.arxiv_2112_04549

section SequentialDispensableBound

/-- A partial matching history of `s` fixed disjoint pairs matching an exploration state `st`. -/
private structure PartialHist (n Δ s : ℕ) where
  a : Fin s → Fin n × Fin Δ
  b : Fin s → Fin n × Fin Δ
  hne : ∀ i : Fin s, a i ≠ b i
  hdisj : ∀ i j : Fin s, i ≠ j → a i ≠ a j ∧ a i ≠ b j ∧ b i ≠ a j ∧ b i ≠ b j
  st : ExploreState n Δ
  hused : st.used = (Finset.univ.image a) ∪ (Finset.univ.image b)
  hseen_card : st.seen.card ≤ s + 2
  hused_seen : ∀ x ∈ st.used, x.1 ∈ st.seen

/-- Configurations extending partial history `H`. -/
private def PartialHist.extSet {n Δ s : ℕ} (H : PartialHist n Δ s) : Finset (Config n Δ) :=
  Finset.univ.filter fun C : Config n Δ ↦ ∀ i : Fin s, C.val (H.a i) = H.b i

private theorem PartialHist.card_extSet {n Δ s m : ℕ} (H : PartialHist n Δ s)
    (hm : 2 * m = Δ * n) (hsm : s ≤ m) :
    H.extSet.card = (2 * (m - s) - 1)‼ := by
  have hcard_prod : Fintype.card (Fin n × Fin Δ) = 2 * m := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm, hm]
  have h := card_perfectMatching_fixing_arcs (α := Fin n × Fin Δ) (r := s) (m := m)
    hcard_prod hsm H.a H.b H.hne H.hdisj
  have hEq : H.extSet = Finset.univ.filter fun M : TauCeti.PerfectMatching (Fin n × Fin Δ) ↦
      ∀ i : Fin s, M.val (H.a i) = H.b i := by
    ext C; rfl
  exact (congrArg Finset.card hEq).trans h

private theorem PartialHist.card_used {n Δ s : ℕ} (H : PartialHist n Δ s) :
    H.st.used.card = 2 * s := by
  rw [H.hused]
  have hdisj : Disjoint (Finset.univ.image H.a) (Finset.univ.image H.b) := by
    rw [Finset.disjoint_left]
    intro x hxa hxb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxa
    obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hxb
    by_cases hij : i = j
    · subst hij; exact H.hne i hEq.symm
    · exact (H.hdisj i j hij).2.1 hEq.symm
  have ha_inj : Function.Injective H.a := fun i j h ↦ by
    by_contra hij; exact (H.hdisj i j hij).1 h
  have hb_inj : Function.Injective H.b := fun i j h ↦ by
    by_contra hij; exact (H.hdisj i j hij).2.2.2 h
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ ha_inj,
    Finset.card_image_of_injective _ hb_inj, Finset.card_univ, Fintype.card_fin]
  omega

/-- Extend a partial history `H` of length `s` by one exposed pair `(p, q)` with `p ∉ H.st.used`,
`q ∉ H.st.used`, `p ≠ q`. -/
private def PartialHist.snoc {n Δ s : ℕ} (H : PartialHist n Δ s)
    (p q : Fin n × Fin Δ) (hp : p ∉ H.st.used) (hq : q ∉ H.st.used) (hpq : p ≠ q)
    (hp_seen : p.1 ∈ H.st.seen) : PartialHist n Δ (s + 1) where
  a := Fin.snoc H.a p
  b := Fin.snoc H.b q
  hne := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa only [Fin.snoc_last] using hpq
    · intro j; simpa only [Fin.snoc_castSucc] using H.hne j
  hdisj := by
    have hnot_a : ∀ i : Fin s, H.a i ≠ p ∧ H.a i ≠ q := fun i ↦
      ⟨fun h ↦ hp (H.hused ▸ Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)),
       fun h ↦ hq (H.hused ▸ Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩))⟩
    have hnot_b : ∀ i : Fin s, H.b i ≠ p ∧ H.b i ≠ q := fun i ↦
      ⟨fun h ↦ hp (H.hused ▸ Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)),
       fun h ↦ hq (H.hused ▸ Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩))⟩
    intro i
    refine Fin.lastCases ?_ ?_ i
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · intro h; exact absurd rfl h
      · intro j' _
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact ⟨(hnot_a j').1.symm, (hnot_b j').1.symm, (hnot_a j').2.symm, (hnot_b j').2.symm⟩
    · intro i' j
      refine Fin.lastCases ?_ ?_ j
      · intro _
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact ⟨(hnot_a i').1, (hnot_a i').2, (hnot_b i').1, (hnot_b i').2⟩
      · intro j' hij
        simp only [Fin.snoc_castSucc]
        exact H.hdisj i' j' fun h ↦ hij (congrArg Fin.castSucc h)
  st := H.st.stepWith p q
  hused := by
    rw [ExploreState.used_stepWith, H.hused]
    ext x
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact Or.inr ⟨Fin.last s, by simp⟩
      · exact Or.inl ⟨Fin.last s, by simp⟩
      · exact Or.inl ⟨i.castSucc, by simp⟩
      · exact Or.inr ⟨i.castSucc, by simp⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · refine Fin.lastCases (Or.inr (Or.inl (by simp)))
          (fun j ↦ Or.inr (Or.inr (Or.inl ⟨j, by simp⟩))) i
      · refine Fin.lastCases (Or.inl (by simp))
          (fun j ↦ Or.inr (Or.inr (Or.inr ⟨j, by simp⟩))) i
  hseen_card := by
    by_cases hqs : q.1 ∈ H.st.seen
    · rw [ExploreState.seen_stepWith_of_mem _ hqs]
      exact H.hseen_card.trans (Nat.le_succ _)
    · rw [ExploreState.seen_stepWith_of_notMem _ hqs]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right H.hseen_card 1)
  hused_seen := by
    intro x hx
    rw [ExploreState.used_stepWith] at hx
    simp only [Finset.mem_insert] at hx
    by_cases hqs : q.1 ∈ H.st.seen
    · rw [ExploreState.seen_stepWith_of_mem _ hqs]
      rcases hx with rfl | rfl | hx
      · exact hqs
      · exact hp_seen
      · exact H.hused_seen x hx
    · rw [ExploreState.seen_stepWith_of_notMem _ hqs]
      simp only [Finset.mem_insert]
      rcases hx with rfl | rfl | hx
      · exact Or.inl rfl
      · exact Or.inr hp_seen
      · exact Or.inr (H.hused_seen x hx)

/-- **Uniform binomial domination for sequential BFS exploration**: starting from any valid partial
history `H` of length `s`, if `s + r ≤ f`, `Δ ≤ f`, and `4 * f ≤ Δ * n`, then for every `d : ℕ`,
the number of configurations `C ∈ H.extSet` incurring at least `d` additional dispensable edges
over the next `r` steps is at most `C(r, d) * (2 * f / n) ^ d * |H.extSet|`. -/
private theorem card_extSet_disp_ge_le {n Δ f m : ℕ} (hΔ : 1 ≤ Δ) (hfΔ : Δ ≤ f)
    (hfn : 4 * f ≤ Δ * n) (hm : 2 * m = Δ * n) :
    ∀ (r s d : ℕ) (H : PartialHist n Δ s), s + r ≤ f →
      ((H.extSet.filter fun C ↦
        H.st.dispCount + d ≤ ((exploreStep C)^[r] H.st).dispCount).card : ℝ) ≤
      (r.choose d : ℝ) * (2 * (f : ℝ) / (n : ℝ)) ^ d * (H.extSet.card : ℝ) := by
  intro r
  induction r with
  | zero =>
    intro s d H _
    cases d with
    | zero => simp
    | succ d =>
      have hemp : H.extSet.filter (fun C ↦
          H.st.dispCount + (d + 1) ≤ ((exploreStep C)^[0] H.st).dispCount) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro C _; simp
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      positivity
  | succ r ih =>
    intro s d H hsr
    cases d with
    | zero =>
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul]
      exact_mod_cast Finset.card_filter_le H.extSet _
    | succ d =>
      by_cases hav : H.st.avail.Nonempty
      · set p := H.st.nextHalfEdge hav with hp_def
        have hp_av := H.st.nextHalfEdge_mem hav
        obtain ⟨hp_seen, hp_nu⟩ := ExploreState.mem_avail.mp hp_av
        let Q : Finset (Fin n × Fin Δ) := (insert p H.st.used)ᶜ
        have hQ_card : Q.card = 2 * (m - s) - 1 := by
          have h1 := H.card_used
          have h2 : (insert p H.st.used).card = 2 * s + 1 := by
            rw [Finset.card_insert_of_notMem hp_nu, h1]
          rw [Finset.card_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm,
            ← hm, h2]
          omega
        have hsm : s + 1 ≤ m := by omega
        have hmaps : ∀ C ∈ H.extSet, C.val p ∈ Q := by
          intro C hC
          rw [Finset.mem_compl, Finset.mem_insert, not_or]
          refine ⟨C.apply_ne p, fun hused ↦ ?_⟩
          rw [H.hused, Finset.mem_union] at hused
          rcases hused with hxa | hxb
          · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hxa
            have hCb : C.val (H.a i) = H.b i := (Finset.mem_filter.mp hC).2 i
            have hp_eq : p = H.b i := by rw [← hCb, hi, C.apply_apply]
            exact hp_nu (H.hused ▸ Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨i, Finset.mem_univ _, hp_eq.symm⟩))
          · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hxb
            have hCb : C.val (H.a i) = H.b i := (Finset.mem_filter.mp hC).2 i
            have hp_eq : p = H.a i := C.val.injective (by rw [← hi, hCb])
            exact hp_nu (H.hused ▸ Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨i, Finset.mem_univ _, hp_eq.symm⟩))
        let Bad := H.extSet.filter fun C ↦
          H.st.dispCount + (d + 1) ≤ ((exploreStep C)^[r + 1] H.st).dispCount
        have hBad_fib : Bad.card = ∑ q ∈ Q, (Bad.filter fun C ↦ C.val p = q).card :=
          Finset.card_eq_sum_card_fiberwise fun C hC ↦ hmaps C (Finset.mem_filter.mp hC).1
        let Q_disp := Q.filter fun q ↦ q.1 ∈ H.st.seen
        let Q_ind := Q.filter fun q ↦ q.1 ∉ H.st.seen
        have hQ_part : Q = Q_disp ∪ Q_ind := by
          ext q
          simp only [Q_disp, Q_ind, Finset.mem_union, Finset.mem_filter]
          by_cases h : q.1 ∈ H.st.seen <;> simp [h]
        have hQ_disj : Disjoint Q_disp Q_ind :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
        have hq_props : ∀ q ∈ Q, q ∉ H.st.used ∧ p ≠ q := fun q hq ↦
          ⟨fun h ↦ (Finset.mem_compl.mp hq) (Finset.mem_insert_of_mem h),
           fun h ↦ (Finset.mem_compl.mp hq) (h ▸ Finset.mem_insert_self p _)⟩
        have hfib_eq : ∀ (q : Fin n × Fin Δ) (hq : q ∈ Q),
            (H.extSet.filter fun C ↦ C.val p = q) =
            (H.snoc p q hp_nu (hq_props q hq).1 (hq_props q hq).2 hp_seen).extSet := by
          intro q hq
          ext C
          dsimp only [PartialHist.extSet, PartialHist.snoc]
          constructor
          · intro hC
            obtain ⟨hCext, hCp⟩ := Finset.mem_filter.mp hC
            have hC' := (Finset.mem_filter.mp hCext).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩
            refine Fin.lastCases ?_ ?_ i
            · simpa only [Fin.snoc_last] using hCp
            · intro j; simpa only [Fin.snoc_castSucc] using hC' j
          · intro hAll
            have hAll' := (Finset.mem_filter.mp hAll).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ ?_⟩, ?_⟩
            · simpa only [Fin.snoc_castSucc] using hAll' j.castSucc
            · simpa only [Fin.snoc_last] using hAll' (Fin.last s)
        have hstep_fac : H.extSet.card = Q.card * (2 * (m - (s + 1)) - 1)‼ := by
          rw [H.card_extSet hm (by omega), hQ_card]
          have h1 : 2 * (m - s) - 1 = 2 * (m - (s + 1)) + 1 := by omega
          rw [h1]
          exact Nat.doubleFactorial_add_one (2 * (m - (s + 1)))
        have hQ_disp_le : (Q_disp.card : ℝ) ≤ (2 * (f : ℝ) / (n : ℝ)) * (Q.card : ℝ) := by
          have hsub : Q_disp ⊆
              (H.st.seen ×ˢ (Finset.univ : Finset (Fin Δ))) \ insert p H.st.used := by
            intro q hq
            obtain ⟨hqQ, hqs⟩ := Finset.mem_filter.mp hq
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨hqs, Finset.mem_univ _⟩,
              Finset.mem_compl.mp hqQ⟩
          have hins_sub : insert p H.st.used ⊆ H.st.seen ×ˢ (Finset.univ : Finset (Fin Δ)) := by
            intro x hx
            simp only [Finset.mem_insert] at hx
            rcases hx with rfl | hx
            · exact Finset.mem_product.mpr ⟨hp_seen, Finset.mem_univ _⟩
            · exact Finset.mem_product.mpr ⟨H.hused_seen x hx, Finset.mem_univ _⟩
          have hcard_d : Q_disp.card ≤ Δ * (s + 2) - (2 * s + 1) := by
            have h1 := Finset.card_le_card hsub
            rw [Finset.card_sdiff_of_subset hins_sub, Finset.card_product, Finset.card_univ,
              Fintype.card_fin, Finset.card_insert_of_notMem hp_nu, H.card_used] at h1
            have h2 : H.st.seen.card * Δ ≤ (s + 2) * Δ := Nat.mul_le_mul_right Δ H.hseen_card
            have h3 : (s + 2) * Δ = Δ * (s + 2) := mul_comm _ _
            omega
          have hnum : Q_disp.card ≤ Δ * f := by
            have hsf : s + 1 ≤ f := by omega
            have : Δ * (s + 2) ≤ Δ * f + 2 * s + 1 := by nlinarith
            omega
          have hden : Δ * n ≤ 2 * Q.card := by omega
          have hn_pos : (0 : ℝ) < (n : ℝ) := by
            have : 0 < n := by nlinarith
            exact Nat.cast_pos.mpr this
          rw [div_mul_eq_mul_div, le_div_iff₀ hn_pos]
          have hnat : Q_disp.card * n ≤ 2 * f * Q.card := by
            have h1 : Δ * (Q_disp.card * n) ≤ Δ * (2 * f * Q.card) := by
              calc Δ * (Q_disp.card * n) = Q_disp.card * (Δ * n) := by ring
                _ ≤ (Δ * f) * (2 * Q.card) := Nat.mul_le_mul hnum hden
                _ = Δ * (2 * f * Q.card) := by ring
            exact Nat.le_of_mul_le_mul_left h1 hΔ
          exact_mod_cast hnat
        have hterm_disp : ∀ q ∈ Q_disp,
            ((Bad.filter fun C ↦ C.val p = q).card : ℝ) ≤
              (r.choose d : ℝ) * (2 * (f : ℝ) / (n : ℝ)) ^ d *
                ((2 * (m - (s + 1)) - 1)‼ : ℝ) := by
          intro q hq
          obtain ⟨hqQ, hqs⟩ := Finset.mem_filter.mp hq
          let H' := H.snoc p q hp_nu (hq_props q hqQ).1 (hq_props q hqQ).2 hp_seen
          have hst' : H'.st.dispCount = H.st.dispCount + 1 :=
            ExploreState.dispCount_stepWith_of_mem H.st hqs
          have hsub : (Bad.filter fun C ↦ C.val p = q) ⊆
              H'.extSet.filter fun C ↦
                H'.st.dispCount + d ≤ ((exploreStep C)^[r] H'.st).dispCount := by
            intro C hC
            obtain ⟨hC_bad, hCp⟩ := Finset.mem_filter.mp hC
            obtain ⟨hC_ext, hge⟩ := Finset.mem_filter.mp hC_bad
            have hC_ext' : C ∈ H'.extSet := by
              rw [← hfib_eq q hqQ]
              exact Finset.mem_filter.mpr ⟨hC_ext, hCp⟩
            have hstep1 : exploreStep C H.st = H'.st := by
              rw [exploreStep_of_nonempty C hav, ← hp_def, hCp]
              rfl
            rw [Function.iterate_succ_apply, hstep1] at hge
            refine Finset.mem_filter.mpr ⟨hC_ext', ?_⟩
            omega
          calc ((Bad.filter fun C ↦ C.val p = q).card : ℝ)
              ≤ ((H'.extSet.filter fun C ↦
                  H'.st.dispCount + d ≤ ((exploreStep C)^[r] H'.st).dispCount).card : ℝ) := by
                exact_mod_cast Finset.card_le_card hsub
            _ ≤ (r.choose d : ℝ) * (2 * (f : ℝ) / (n : ℝ)) ^ d * (H'.extSet.card : ℝ) :=
                ih (s + 1) d H' (by omega)
            _ = (r.choose d : ℝ) * (2 * (f : ℝ) / (n : ℝ)) ^ d *
                  ((2 * (m - (s + 1)) - 1)‼ : ℝ) := by
                rw [H'.card_extSet hm hsm]
        have hterm_ind : ∀ q ∈ Q_ind,
            ((Bad.filter fun C ↦ C.val p = q).card : ℝ) ≤
              (r.choose (d + 1) : ℝ) * (2 * (f : ℝ) / (n : ℝ)) ^ (d + 1) *
                ((2 * (m - (s + 1)) - 1)‼ : ℝ) := by
          intro q hq
          obtain ⟨hqQ, hqs⟩ := Finset.mem_filter.mp hq
          let H' := H.snoc p q hp_nu (hq_props q hqQ).1 (hq_props q hqQ).2 hp_seen
          have hst' : H'.st.dispCount = H.st.dispCount :=
            ExploreState.dispCount_stepWith_of_notMem H.st hqs
          have hsub : (Bad.filter fun C ↦ C.val p = q) ⊆
              H'.extSet.filter fun C ↦
                H'.st.dispCount + (d + 1) ≤ ((exploreStep C)^[r] H'.st).dispCount := by
            intro C hC
            obtain ⟨hC_bad, hCp⟩ := Finset.mem_filter.mp hC
            obtain ⟨hC_ext, hge⟩ := Finset.mem_filter.mp hC_bad
            have hC_ext' : C ∈ H'.extSet := by
              rw [← hfib_eq q hqQ]
              exact Finset.mem_filter.mpr ⟨hC_ext, hCp⟩
            have hstep1 : exploreStep C H.st = H'.st := by
              rw [exploreStep_of_nonempty C hav, ← hp_def, hCp]
              rfl
            rw [Function.iterate_succ_apply, hstep1] at hge
            refine Finset.mem_filter.mpr ⟨hC_ext', ?_⟩
            omega
          calc ((Bad.filter fun C ↦ C.val p = q).card : ℝ)
              ≤ ((H'.extSet.filter fun C ↦
                  H'.st.dispCount + (d + 1) ≤
                    ((exploreStep C)^[r] H'.st).dispCount).card : ℝ) := by
                exact_mod_cast Finset.card_le_card hsub
            _ ≤ (r.choose (d + 1) : ℝ) * (2 * (f : ℝ) / (n : ℝ)) ^ (d + 1) *
                  (H'.extSet.card : ℝ) :=
                ih (s + 1) (d + 1) H' (by omega)
            _ = (r.choose (d + 1) : ℝ) * (2 * (f : ℝ) / (n : ℝ)) ^ (d + 1) *
                  ((2 * (m - (s + 1)) - 1)‼ : ℝ) := by
                rw [H'.card_extSet hm hsm]
        have hQ_ind_le : (Q_ind.card : ℝ) ≤ (Q.card : ℝ) := by
          exact_mod_cast Finset.card_filter_le Q _
        have htot_real : (H.extSet.card : ℝ) =
            (Q.card : ℝ) * ((2 * (m - (s + 1)) - 1)‼ : ℝ) := by
          exact_mod_cast hstep_fac
        calc (Bad.card : ℝ)
            = ∑ q ∈ Q, ((Bad.filter fun C ↦ C.val p = q).card : ℝ) := by
              rw [hBad_fib, Nat.cast_sum]
          _ = (∑ q ∈ Q_disp, ((Bad.filter fun C ↦ C.val p = q).card : ℝ)) +
              (∑ q ∈ Q_ind, ((Bad.filter fun C ↦ C.val p = q).card : ℝ)) := by
              rw [hQ_part, Finset.sum_union hQ_disj]
          _ ≤ (∑ _q ∈ Q_disp, (r.choose d : ℝ) * (2 * (f : ℝ) / (n : ℝ)) ^ d *
                ((2 * (m - (s + 1)) - 1)‼ : ℝ)) +
              (∑ _q ∈ Q_ind, (r.choose (d + 1) : ℝ) * (2 * (f : ℝ) / (n : ℝ)) ^ (d + 1) *
                ((2 * (m - (s + 1)) - 1)‼ : ℝ)) :=
              add_le_add (Finset.sum_le_sum hterm_disp) (Finset.sum_le_sum hterm_ind)
          _ = (Q_disp.card : ℝ) * ((r.choose d : ℝ) * (2 * (f : ℝ) / (n : ℝ)) ^ d *
                ((2 * (m - (s + 1)) - 1)‼ : ℝ)) +
              (Q_ind.card : ℝ) * ((r.choose (d + 1) : ℝ) * (2 * (f : ℝ) / (n : ℝ)) ^ (d + 1) *
                ((2 * (m - (s + 1)) - 1)‼ : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((2 * (f : ℝ) / (n : ℝ)) * (Q.card : ℝ)) *
                ((r.choose d : ℝ) * (2 * (f : ℝ) / (n : ℝ)) ^ d *
                  ((2 * (m - (s + 1)) - 1)‼ : ℝ)) +
              (Q.card : ℝ) * ((r.choose (d + 1) : ℝ) * (2 * (f : ℝ) / (n : ℝ)) ^ (d + 1) *
                ((2 * (m - (s + 1)) - 1)‼ : ℝ)) := by
              refine add_le_add ?_ ?_
              · exact mul_le_mul_of_nonneg_right hQ_disp_le (by positivity)
              · exact mul_le_mul_of_nonneg_right hQ_ind_le (by positivity)
          _ = ((r.choose d : ℝ) + (r.choose (d + 1) : ℝ)) * (2 * (f : ℝ) / (n : ℝ)) ^ (d + 1) *
                ((Q.card : ℝ) * ((2 * (m - (s + 1)) - 1)‼ : ℝ)) := by
              rw [pow_succ]; ring
          _ = ((r + 1).choose (d + 1) : ℝ) * (2 * (f : ℝ) / (n : ℝ)) ^ (d + 1) *
                (H.extSet.card : ℝ) := by
              rw [← htot_real, Nat.choose_succ_succ, Nat.cast_add]
      · have hemp : H.extSet.filter (fun C ↦
            H.st.dispCount + (d + 1) ≤ ((exploreStep C)^[r + 1] H.st).dispCount) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro C _
          have hfix : ∀ t : ℕ, (exploreStep C)^[t] H.st = H.st := by
            intro t
            induction t with
            | zero => rfl
            | succ t ih =>
              rw [Function.iterate_succ_apply', ih]
              exact exploreStep_of_not_nonempty C hav
          rw [hfix (r + 1)]
          omega
        rw [hemp, Finset.card_empty, Nat.cast_zero]
        positivity

/-- **Sequential dispensable-edge binomial tail bound (`main.tex:538`)**: for `Δ ≥ 1`,
`Δ ≤ f`, `4 * f ≤ Δ * n`, and `Even (Δ * n)`, the probability that at least `g` of the first `f`
BFS-exposed edges from `{v, w}` are dispensable is at most `C(f, g) * (2 * f / n) ^ g`. -/
theorem prob_dispCount_ge_le {n Δ : ℕ} (hΔ : 1 ≤ Δ)
    (v w : Fin n) {f g : ℕ} (hfΔ : Δ ≤ f) (hfn : 4 * f ≤ Δ * n) (heven : Even (Δ * n))
    [Nonempty (Config n Δ)] :
    ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
      {C | g ≤ (exploreState C v w f).dispCount}).toReal ≤
      (f.choose g : ℝ) * (2 * (f : ℝ) / (n : ℝ)) ^ g := by
  classical
  obtain ⟨m, hm⟩ := heven
  have hm_eq : 2 * m = Δ * n := by omega
  let H₀ : PartialHist n Δ 0 :=
    { a := Fin.elim0
      b := Fin.elim0
      hne := fun i ↦ Fin.elim0 i
      hdisj := fun i ↦ Fin.elim0 i
      st := ExploreState.init v w
      hused := by simp [ExploreState.used_init]
      hseen_card := by
        rw [ExploreState.seen_init, zero_add]
        exact (Finset.card_insert_le _ _).trans (by simp)
      hused_seen := by simp [ExploreState.used_init] }
  have hExt_univ : H₀.extSet = Finset.univ := by
    ext C; simp [H₀, PartialHist.extSet]
  have h := card_extSet_disp_ge_le hΔ hfΔ hfn hm_eq f 0 g H₀ (by omega)
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hfilt : (Finset.univ.filter fun C : Config n Δ ↦
      C ∈ {C | g ≤ (exploreState C v w f).dispCount}) =
      H₀.extSet.filter fun C ↦
        H₀.st.dispCount + g ≤ ((exploreStep C)^[f] H₀.st).dispCount := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, hExt_univ,
      H₀, ExploreState.dispCount_init, zero_add, exploreState_eq_iterate]
  rw [hfilt, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  simpa [hExt_univ, Finset.card_univ] using h

/-- **Stirling-free exponential tail bound (`main.tex:539`)**: for `1 ≤ g`,
`P[dispCount(f) ≥ g] ≤ (2 * e * f ^ 2 / (g * n)) ^ g`. -/
theorem prob_dispCount_ge_le_exp {n Δ : ℕ} (hΔ : 1 ≤ Δ)
    (v w : Fin n) {f g : ℕ} (hg : 1 ≤ g) (hfΔ : Δ ≤ f) (hfn : 4 * f ≤ Δ * n)
    (heven : Even (Δ * n)) [Nonempty (Config n Δ)] :
    ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
      {C | g ≤ (exploreState C v w f).dispCount}).toReal ≤
      (2 * Real.exp 1 * (f : ℝ) ^ 2 / ((g : ℝ) * (n : ℝ))) ^ g := by
  refine (prob_dispCount_ge_le hΔ v w hfΔ hfn heven).trans ?_
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by nlinarith
    exact Nat.cast_pos.mpr this
  have hch : (f.choose g : ℝ) ≤ (Real.exp 1 * (f : ℝ) / (g : ℝ)) ^ g := by
    have hdesc : (f.choose g : ℝ) * (g ! : ℝ) ≤ (f : ℝ) ^ g := by
      have h1 : g ! * f.choose g = f.descFactorial g :=
        (Nat.descFactorial_eq_factorial_mul_choose f g).symm
      have h2 : f.descFactorial g ≤ f ^ g := Nat.descFactorial_le_pow f g
      have h3 : f.choose g * g ! ≤ f ^ g := by rw [mul_comm, h1]; exact h2
      exact_mod_cast h3
    have hexp : (g : ℝ) ^ g / (g ! : ℝ) ≤ Real.exp (g : ℝ) :=
      Real.pow_div_factorial_le_exp (g : ℝ) (Nat.cast_nonneg g) g
    have hexp_pow : Real.exp (g : ℝ) = (Real.exp 1) ^ g := by
      rw [← Real.exp_nat_mul, mul_one]
    have hfac_pos : (0 : ℝ) < (g ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos g)
    have h1 : (f.choose g : ℝ) ≤ (f : ℝ) ^ g / (g ! : ℝ) := (le_div_iff₀ hfac_pos).mpr hdesc
    calc (f.choose g : ℝ)
        ≤ (f : ℝ) ^ g / (g ! : ℝ) := h1
      _ = ((f : ℝ) / (g : ℝ)) ^ g * ((g : ℝ) ^ g / (g ! : ℝ)) := by
          rw [div_pow]; field_simp
      _ ≤ ((f : ℝ) / (g : ℝ)) ^ g * (Real.exp 1) ^ g := by
          rw [← hexp_pow]
          exact mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (Real.exp 1 * (f : ℝ) / (g : ℝ)) ^ g := by
          rw [← mul_pow]; congr 1; ring
  calc (f.choose g : ℝ) * (2 * (f : ℝ) / (n : ℝ)) ^ g
      ≤ (Real.exp 1 * (f : ℝ) / (g : ℝ)) ^ g * (2 * (f : ℝ) / (n : ℝ)) ^ g :=
        mul_le_mul_of_nonneg_right hch (by positivity)
    _ = (2 * Real.exp 1 * (f : ℝ) ^ 2 / ((g : ℝ) * (n : ℝ))) ^ g := by
        rw [← mul_pow]; congr 1; field_simp

end SequentialDispensableBound

end Papers.arxiv_2112_04549
