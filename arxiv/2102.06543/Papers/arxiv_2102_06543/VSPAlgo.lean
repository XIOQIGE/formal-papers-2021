module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Simard, Clémence Magnien, Matthieu
   Latapy, "Computing Betweenness Centrality in Link Streams", arXiv:2102.06543,
   https://arxiv.org/abs/2102.06543, DOI: https://doi.org/10.7155/jgaa.00620. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06543.VSP
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Lemma 2, Algorithm 1 (`VSP`), and Theorem 1

This module formalizes Lemma 2 (`lem:pred` / `lem:vsp-step`, `main.tex:311-335`), Algorithm 1
(`alg:vsp`, `main.tex:359-395`), and Theorem 1 (`main.tex:397-406`) of Frédéric Simard, Clémence
Magnien, and Matthieu Latapy, *"Computing Betweenness Centrality in Link Streams"*
(`arXiv:2102.06543`).

## Main definitions

* `LinkStream.vspDistStep`: two-queue BFS on `(X, Q)` computing `Dist[(t', ·)]` from `Dist[(t, ·)]`
  (Algorithm 1, lines 371–378).
* `LinkStream.vspVolStep`: bottom-up volume loop in increasing order of `Dist[(t', w)]`
  (Algorithm 1, lines 380–388).
* `LinkStream.vspAlgoLoop`, `LinkStream.vspAlgo`: Algorithm 1 (`alg:vsp`, lines 359–395).

## Main results

* `LinkStream.volume_sp_step` (Lemma 2, `lem:pred` / `lem:vsp-step`): volume step decomposition
  of `|SP((i, u), (t', w))|` into `A ⊔ B`.
* `LinkStream.vspDistStep_eq_edist`: correctness of the two-queue BFS distance step.
* `LinkStream.vspVolStep_eq_spVolume`: correctness of the bottom-up volume step.
* `LinkStream.vspAlgo_eq_spVolume` (Theorem 1): Algorithm 1 computes `|SP((i, u), (j, v))|`.
-/

public section

namespace Papers.arxiv_2102_06543

namespace LinkStream

variable {V : Type*} [Fintype V]

/-! ### Lemma 2 (`lem:pred` / `lem:vsp-step`) -/

/-- Lemma 2 (`lem:pred` / `lem:vsp-step`, `main.tex:311-335`): for `i ≤ t < t'` with no event time
in `]t, t'[` and `w` reachable from `(i, u)` by time `t'`, `|SP((i, u), (t', w))|` equals the sum of
the `X`-term (paths arriving before `t'`) and the `Y`-term (paths taking a final jump at `t'`). -/
public theorem volume_sp_step (L : LinkStream V) {i t t' : ℝ}
    (hit : i ≤ t) (hlt : t < t') (hno : ∀ e ∈ L.eventTimes, ¬ (t < e ∧ e < t'))
    (u w : V) (hreach : L.Reachable i u t' w) :
    let _ : DecidableEq V := Classical.decEq V
    let _ : DecidableRel (L.snapshot t').Adj := Classical.decRel _
    let X : Finset V := Finset.univ.filter fun x ↦
      L.edist i u t x + (L.snapshotRight t).edist x w = L.edist i u t' w
    let Y : Finset V := Finset.univ.filter fun y ↦
      (L.snapshot t').Adj y w ∧ L.edist i u t' y + 1 = L.edist i u t' w
    L.spVolume i u t' w =
      (Volume.finsetSum X fun x ↦ (L.spVolume i u t x).mul (L.openSpVolume t t' x w)).add
      (Volume.finsetSum Y fun y ↦ L.spVolume i u t' y) := by
  classical
  dsimp only
  let X : Finset V := Finset.univ.filter fun x ↦
    L.edist i u t x + (L.snapshotRight t).edist x w = L.edist i u t' w
  let Y : Finset V := Finset.univ.filter fun y ↦
    (L.snapshot t').Adj y w ∧ L.edist i u t' y + 1 = L.edist i u t' w
  have hd_ne_top : L.edist i u t' w ≠ ⊤ := (L.edist_ne_top_iff_reachable i u t' w).mpr hreach
  let A_of (x : V) : Set (TemporalSeq V) := pathConcat (L.spSet i u t x) (L.spOpenSet t t' x w)
  let B_of (y : V) : Set (TemporalSeq V) :=
    pathConcat (L.spSet i u t' y) {TemporalSeq.single y t' w}
  let A : Set (TemporalSeq V) := ⋃ x ∈ X, A_of x
  let B : Set (TemporalSeq V) := ⋃ y ∈ Y, B_of y
  have hA_spec : ∀ x ∈ X,
      IsFiniteDisjointUnionSliding (A_of x) ∧
      pathSetVolume (A_of x) = (L.spVolume i u t x).mul (L.openSpVolume t t' x w) := by
    intro x hx
    have hsum := (Finset.mem_filter.mp hx).2
    have hdx_ne : L.edist i u t x ≠ ⊤ := by
      intro h; rw [h, top_add] at hsum; exact hd_ne_top hsum.symm
    have h1 := L.sp_isFiniteDisjointUnion_slidingSet i u t x
    have ⟨h2, hv2⟩ := L.volume_spOpen_eq hlt hno x w
    have ⟨hsl, hvol⟩ := pathSetVolume_concat h1 h2 (L.edist i u t x).toNat x t
      (fun p hp ↦ by
        have : (p.steps.length : ℕ∞) = ((L.edist i u t x).toNat : ℕ∞) := by
          rw [ENat.natCast_toNat hdx_ne]; exact hp.2
        exact Nat.cast_injective this)
      (fun p hp ↦ hp.1.2.2.1)
      (fun q hq ↦ hq.1.2.1)
      (fun p hp r hr ↦ (hp.1.2.2.2.2.1 r hr).2)
      (fun q hq r hr ↦ le_of_lt (hq.2.1 r hr).1)
    exact ⟨hsl, by rw [hvol, hv2]; rfl⟩
  have hB_spec : ∀ y ∈ Y,
      IsFiniteDisjointUnionSliding (B_of y) ∧
      pathSetVolume (B_of y) = L.spVolume i u t' y := by
    intro y hy
    have hsum := (Finset.mem_filter.mp hy).2.2
    have hdy_ne : L.edist i u t' y ≠ ⊤ := by
      intro h; rw [h, top_add] at hsum; exact hd_ne_top hsum.symm
    have h1 := L.sp_isFiniteDisjointUnion_slidingSet i u t' y
    let Sy : SlidingSet V := ⟨y, [(TimeInterval.singleton t', w)], by simp⟩
    have hSy_set : Sy.toSet = {TemporalSeq.single y t' w} := by
      ext q
      rw [Sy.mem_toSet_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hhead, hlen, hsteps, _⟩
        cases hq : q.steps with
        | nil => simp [Sy, hq] at hlen
        | cons s rest =>
          have hrnil : rest = [] := List.eq_nil_of_length_eq_zero (by
            simp only [Sy, hq, List.length_cons, List.length_nil] at hlen; omega)
          subst hrnil
          have h0 := hsteps 0 (by simp [hq])
          simp only [Sy, hq, List.getElem_cons_zero, TimeInterval.toSet_singleton,
            Set.mem_singleton_iff] at h0
          refine TemporalSeq.ext hhead ?_
          simp only [hq, TemporalSeq.single_steps, List.cons.injEq, and_true]
          exact Prod.ext h0.2 h0.1
      · rintro rfl
        refine ⟨rfl, rfl, fun r hr ↦ ?_, fun r₁ r₂ h₁ h₂ _ ↦ ?_⟩
        · have hr0 : r = 0 := by simp [TemporalSeq.single_steps] at hr; omega
          subst hr0; simp [Sy, TemporalSeq.single_steps]
        · have h10 : r₁ = 0 := by simp [TemporalSeq.single_steps] at h₁; omega
          have h20 : r₂ = 0 := by simp [TemporalSeq.single_steps] at h₂; omega
          subst h10 h20; exact le_rfl
    have hSy_vol : pathSetVolume {TemporalSeq.single y t' w} = Volume.one := by
      rw [← hSy_set, pathSetVolume_slidingSet]
      have hns : Sy.nonSingletonBounds = [] := by
        rw [SlidingSet.nonSingletonBounds_eq]
        simp [Sy, TimeInterval.isSingleton_singleton]
      ext
      · rw [SlidingSet.volume_size, SlidingSet.size_eq_iterIntegral, hns,
          SlidingSet.iterIntegral_nil]; rfl
      · rw [SlidingSet.volume_dim, SlidingSet.dim_eq_length_nonSingletonBounds, hns]; rfl
    have ⟨hsl, hvol⟩ := pathSetVolume_concat h1
      (hSy_set ▸ isFiniteDisjointUnionSliding_singleton Sy)
      (L.edist i u t' y).toNat y t'
      (fun p hp ↦ by
        have : (p.steps.length : ℕ∞) = ((L.edist i u t' y).toNat : ℕ∞) := by
          rw [ENat.natCast_toNat hdy_ne]; exact hp.2
        exact Nat.cast_injective this)
      (fun p hp ↦ hp.1.2.2.1)
      (fun q hq ↦ by rw [Set.mem_singleton_iff.mp hq]; rfl)
      (fun p hp r hr ↦ (hp.1.2.2.2.2.1 r hr).2)
      (fun q hq r hr ↦ by
        have hqeq : q = TemporalSeq.single y t' w := Set.mem_singleton_iff.mp hq
        subst hqeq
        have hr0 : r = 0 := by simp [TemporalSeq.single_steps] at hr; omega
        subst hr0; exact le_rfl)
    refine ⟨hsl, ?_⟩
    rw [hvol, hSy_vol]
    exact Volume.mul_one (L.spVolume_valid i u t' y)
  have hA_disj : (X : Set V).PairwiseDisjoint A_of := by
    intro x₁ hx₁ x₂ hx₂ hne
    clear hx₁ hx₂
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro r hr₁ hr₂
    rcases mem_pathConcat_iff.mp hr₁ with ⟨p₁, hp₁, q₁, hq₁, _, rfl⟩
    rcases mem_pathConcat_iff.mp hr₂ with ⟨p₂, hp₂, q₂, hq₂, _, heq⟩
    have hlen_eq : p₁.steps.length = p₂.steps.length := by
      have hst := congrArg TemporalSeq.steps heq
      simp only [TemporalSeq.append_steps] at hst
      have hlt_contra : ∀ {a₁ a₂ : V} {p₁ q₁ p₂ q₂ : TemporalSeq V},
          p₂ ∈ L.spSet i u t a₂ → q₁ ∈ L.spOpenSet t t' a₁ w →
          p₁.steps ++ q₁.steps = p₂.steps ++ q₂.steps →
          p₁.steps.length < p₂.steps.length → False := by
        intro a₁ a₂ p₁ q₁ p₂ q₂ hp₂ hq₁ hst hlt_len
        have hidx : p₁.steps.length < (p₁.steps ++ q₁.steps).length := by
          rw [hst, List.length_append]; omega
        have hq₁_pos : 0 < q₁.steps.length := by
          rw [List.length_append] at hidx; omega
        have hget := congrArg (fun l ↦ l[p₁.steps.length]?) hst
        have hle1 : p₁.steps.length ≤ p₁.steps.length := le_rfl
        rw [List.getElem?_append_right hle1, Nat.sub_self, List.getElem?_eq_getElem hq₁_pos,
          List.getElem?_append_left hlt_len, List.getElem?_eq_getElem hlt_len,
          Option.some.injEq] at hget
        have hgt_t : t < (q₁.steps[0]'hq₁_pos).1 := (hq₁.2.1 0 hq₁_pos).1
        have hle_t : (p₂.steps[p₁.steps.length]'hlt_len).1 ≤ t :=
          (hp₂.1.2.2.2.2.1 p₁.steps.length hlt_len).2
        rw [hget] at hgt_t
        linarith
      rcases lt_trichotomy p₁.steps.length p₂.steps.length with hlt_len | heq_len | hgt_len
      · exact absurd hlt_len (hlt_contra hp₂ hq₁ hst)
      · exact heq_len
      · exact absurd hgt_len (hlt_contra hp₁ hq₂ hst.symm)
    have hst := congrArg TemporalSeq.steps heq
    simp only [TemporalSeq.append_steps] at hst
    have hp_steps := (List.append_inj hst hlen_eq).1
    have hp_eq : p₁ = p₂ :=
      TemporalSeq.ext (by have := congrArg TemporalSeq.head heq; simpa using this) hp_steps
    exact hne (hp₁.1.2.2.1.symm.trans (hp_eq ▸ hp₂.1.2.2.1))
  have hB_disj : (Y : Set V).PairwiseDisjoint B_of := by
    intro y₁ _ y₂ _ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro r hr₁ hr₂
    rcases mem_pathConcat_iff.mp hr₁ with ⟨p₁, hp₁, q₁, hq₁, _, rfl⟩
    rcases mem_pathConcat_iff.mp hr₂ with ⟨p₂, hp₂, q₂, hq₂, _, heq⟩
    rw [Set.mem_singleton_iff] at hq₁ hq₂
    subst hq₁ hq₂
    have hst := congrArg TemporalSeq.steps heq
    simp only [TemporalSeq.append_steps, TemporalSeq.single_steps] at hst
    have hp_steps : p₁.steps = p₂.steps := List.append_cancel_right hst
    have hp_eq : p₁ = p₂ :=
      TemporalSeq.ext (by have := congrArg TemporalSeq.head heq; simpa using this) hp_steps
    exact hne (hp₁.1.2.2.1.symm.trans (hp_eq ▸ hp₂.1.2.2.1))
  have hAB_disj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro r hrA hrB
    simp only [A, Set.mem_iUnion, exists_prop] at hrA
    simp only [B, Set.mem_iUnion, exists_prop] at hrB
    rcases hrA with ⟨x, _, hrA⟩
    rcases hrB with ⟨y, _, hrB⟩
    rcases mem_pathConcat_iff.mp hrA with ⟨p₁, hp₁, q₁, hq₁, _, rfl⟩
    rcases mem_pathConcat_iff.mp hrB with ⟨p₂, _, q₂, hq₂, _, heq⟩
    rw [Set.mem_singleton_iff] at hq₂; subst hq₂
    have hlt_all : ∀ (m : ℕ) (hm : m < (p₁.append q₁).steps.length),
        ((p₁.append q₁).steps[m]'hm).1 < t' := by
      intro m hm
      have hm' : m < p₁.steps.length + q₁.steps.length := by simpa using hm
      by_cases hmp : m < p₁.steps.length
      · simp only [TemporalSeq.append_steps, List.getElem_append_left hmp]
        exact lt_of_le_of_lt (hp₁.1.2.2.2.2.1 m hmp).2 hlt
      · push Not at hmp
        have hmq : m - p₁.steps.length < q₁.steps.length := by omega
        simp only [TemporalSeq.append_steps, List.getElem_append_right hmp]
        exact (hq₁.2.1 (m - p₁.steps.length) hmq).2
    have hlast_idx : p₂.steps.length < (p₁.append q₁).steps.length := by
      rw [heq]; simp [TemporalSeq.single_steps]
    have hlt_t' := hlt_all p₂.steps.length hlast_idx
    have hget : ((p₁.append q₁).steps[p₂.steps.length]'hlast_idx).1 = t' := by
      have hst := congrArg (fun p : TemporalSeq V ↦ p.steps[p₂.steps.length]?) heq
      rw [List.getElem?_eq_getElem hlast_idx] at hst
      simp only [TemporalSeq.append_steps, TemporalSeq.single_steps,
        List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
        Option.some.injEq] at hst
      exact congrArg Prod.fst hst
    linarith
  have hset_eq : L.spSet i u t' w = A ∪ B := by
    ext r
    constructor
    · intro hr
      by_cases hlast_t' : ∃ (hne : r.steps ≠ []), (r.steps.getLast hne).1 = t'
      · right
        rcases hlast_t' with ⟨hne, hlast_eq⟩
        have hpos : 0 < r.steps.length := List.length_pos_of_ne_nil hne
        let k := r.steps.length - 1
        let y := r.vertex k
        have hk_le : k ≤ r.steps.length := Nat.sub_le _ _
        have htake : L.IsPath i u t' y (r.take k) :=
          hr.1.take hk_le (hit.trans (le_of_lt hlt)) fun m hm _ ↦ (hr.1.2.2.2.2.1 m hm).2
        have hadj : (L.snapshot t').Adj y w := by
          have h := hr.1.2.2.2.1 k (by omega)
          have htk : (r.steps[k]'(by omega)).1 = t' := by
            simpa [List.getLast_eq_getElem] using hlast_eq
          have hvk1 : r.vertex (k + 1) = w := by
            have : k + 1 = r.steps.length := by omega
            rw [this, r.vertex_length, hr.1.2.2.1]
          simpa [y, htk, hvk1] using h
        have hdist_le : L.edist i u t' y ≤ k := by
          have : (r.take k).length = k := by simp [TemporalSeq.length_eq_steps_length, hk_le]
          exact this ▸ L.edist_le_length htake
        have hdist_ge : L.edist i u t' w ≤ L.edist i u t' y + 1 := by
          calc L.edist i u t' w
              ≤ L.edist i u t' y + L.edist t' y t' w := L.edist_triangle i t' t' u y w
            _ ≤ L.edist i u t' y + 1 :=
                add_le_add_right (L.edist_le_length (isPath_single le_rfl le_rfl hadj)) _
        have hdist_y : L.edist i u t' y = k := by
          apply le_antisymm hdist_le
          by_contra hlt_y; push Not at hlt_y
          have hne_y : L.edist i u t' y ≠ ⊤ := ne_top_of_lt hlt_y
          have hlt_nat : (L.edist i u t' y).toNat < k := by
            rw [← ENat.natCast_toNat hne_y] at hlt_y
            exact Nat.cast_lt.mp hlt_y
          have hle_k : L.edist i u t' y + 1 ≤ k := by
            rw [← ENat.natCast_toNat hne_y]
            change (((L.edist i u t' y).toNat + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞)
            exact Nat.cast_le.mpr hlt_nat
          have hcontra : L.edist i u t' w ≤ k := hdist_ge.trans hle_k
          rw [← hr.2] at hcontra
          have : r.steps.length ≤ k := Nat.cast_le.mp hcontra
          omega
        have hy_mem : y ∈ Y := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, ?_⟩
          rw [hdist_y, ← hr.2]
          change ((k : ℕ∞) + (1 : ℕ)) = (r.steps.length : ℕ∞)
          rw [← Nat.cast_add, show k + 1 = r.steps.length by omega]
        have hr_eq : r = (r.take k).append (TemporalSeq.single y t' w) := by
          have hdrop_eq : r.drop k = TemporalSeq.single y t' w := by
            refine TemporalSeq.ext (r.drop_head k) ?_
            simp only [TemporalSeq.drop_steps, TemporalSeq.single_steps]
            have hdrop_len : (r.steps.drop k).length = 1 := by simp [k]; omega
            cases hd : r.steps.drop k with
            | nil => simp [hd] at hdrop_len
            | cons a rest =>
              have hrnil : rest = [] := List.eq_nil_of_length_eq_zero (by
                simp only [hd, List.length_cons] at hdrop_len; omega)
              subst hrnil
              have ha_eq : a = r.steps[k]'(by omega) := by
                have := congrArg (fun l ↦ l[0]?) hd
                simp [List.getElem?_drop,
                  List.getElem?_eq_getElem (show k < r.steps.length by omega)] at this
                exact this.symm
              have htk : (r.steps[k]'(by omega)).1 = t' := by
                simpa [List.getLast_eq_getElem] using hlast_eq
              have hwk : (r.steps[k]'(by omega)).2 = w := by
                have := hr.1.2.2.1
                rw [r.last_of_steps_ne_nil hne, List.getLast_eq_getElem] at this
                exact this
              simp only [List.cons.injEq, and_true, ha_eq]
              exact Prod.ext htk hwk
          rw [← hdrop_eq, r.append_take_drop k]
        refine Set.mem_biUnion hy_mem (mem_pathConcat_iff.mpr
          ⟨r.take k, ⟨htake, by simp [TemporalSeq.length_eq_steps_length, hk_le, hdist_y]⟩,
            TemporalSeq.single y t' w, Set.mem_singleton _, r.last_take hk_le, hr_eq⟩)
      · left
        have hlt_t' : ∀ (m : ℕ) (hm : m < r.steps.length), (r.steps[m]'hm).1 < t' := by
          intro m hm
          have hne : r.steps ≠ [] := List.ne_nil_of_length_pos (Nat.pos_of_ne_zero (by omega))
          have hle_last : (r.steps[m]'hm).1 ≤ (r.steps.getLast hne).1 := by
            rw [List.getLast_eq_getElem]
            exact hr.1.2.2.2.2.2 m (r.steps.length - 1) hm (by omega) (by omega)
          have hlast_le : (r.steps.getLast hne).1 ≤ t' := by
            rw [List.getLast_eq_getElem]; exact (hr.1.2.2.2.2.1 _ (by omega)).2
          have hlast_ne : (r.steps.getLast hne).1 ≠ t' := fun h ↦ hlast_t' ⟨hne, h⟩
          exact lt_of_le_of_lt hle_last (lt_of_le_of_ne hlast_le hlast_ne)
        let S : Finset (Fin r.steps.length) := Finset.univ.filter fun m ↦ (r.steps[m]).1 ≤ t
        let l : ℕ := if hS : S.Nonempty then (S.max' hS).val + 1 else 0
        have hl_le : l ≤ r.steps.length := by
          dsimp [l]; split_ifs with hS
          · exact Nat.succ_le_of_lt (S.max' hS).isLt
          · exact Nat.zero_le _
        have hpre : ∀ (m : ℕ) (hm : m < r.steps.length), m < l → (r.steps[m]'hm).1 ≤ t := by
          intro m hm hml
          dsimp [l] at hml; split_ifs at hml with hS
          · exact (hr.1.2.2.2.2.2 m (S.max' hS).val hm (S.max' hS).isLt
              (Nat.le_of_lt_succ hml)).trans (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
          · omega
        have hsuf : ∀ (m : ℕ) (hm : m < r.steps.length), l ≤ m → t < (r.steps[m]'hm).1 := by
          intro m hm hlm
          by_contra hle; push Not at hle
          have hmem : (⟨m, hm⟩ : Fin r.steps.length) ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
          have hSne : S.Nonempty := ⟨⟨m, hm⟩, hmem⟩
          have hle_max := Finset.le_max' S ⟨m, hm⟩ hmem
          dsimp [l] at hlm; simp only [hSne, ↓reduceDIte] at hlm
          exact not_lt_of_ge hle_max (Nat.lt_of_succ_le hlm)
        let x := r.vertex l
        have htake : L.IsPath i u t x (r.take l) := hr.1.take hl_le hit hpre
        have hdrop : L.IsPath t x t' w (r.drop l) :=
          hr.1.drop hl_le (le_of_lt hlt) fun m hm hlm ↦ le_of_lt (hsuf m hm hlm)
        have hdrop_ioo : ∀ (m : ℕ) (hm : m < (r.drop l).steps.length),
            t < ((r.drop l).steps[m]'hm).1 ∧ ((r.drop l).steps[m]'hm).1 < t' := by
          intro m hm
          have hm' : l + m < r.steps.length := by simp [TemporalSeq.drop_steps] at hm; omega
          simpa [TemporalSeq.drop_steps] using And.intro (hsuf (l + m) hm' (Nat.le_add_right l m))
            (hlt_t' (l + m) hm')
        have hwalk_gt : ∀ (steps : List (ℝ × V)) (a b : V),
            L.IsPath t a t' b ⟨a, steps⟩ →
            (∀ (m : ℕ) (hm : m < steps.length), t < (steps[m]'hm).1 ∧ (steps[m]'hm).1 < t') →
            (L.snapshotRight t).edist a b ≤ steps.length := by
          intro steps
          induction steps with
          | nil =>
            intro a b hpa _
            have hab : a = b := by
              have := hpa.2.2.1; rw [TemporalSeq.last_of_steps_nil rfl] at this; exact this
            subst hab; simp
          | cons s rest ih =>
            intro a b hpa hioo'
            have hs_ioo := hioo' 0 (by simp)
            have hadj0 : (L.snapshotRight t).Adj a s.2 := by
              have h0 := hpa.2.2.2.1 0 (by simp)
              rw [TemporalSeq.vertex_zero, TemporalSeq.vertex_succ _ (by simp)] at h0
              rwa [L.snapshot_eq_snapshotRight_of_mem_Ioo hno hs_ioo.1 hs_ioo.2] at h0
            have hdrop' : L.IsPath t s.2 t' b ⟨s.2, rest⟩ := by
              have hd := hpa.drop (r := 1) (by simp) (le_of_lt hlt)
                (fun m hm _ ↦ (hpa.2.2.2.2.1 m hm).1)
              have hv1 : (⟨a, s :: rest⟩ : TemporalSeq V).vertex 1 = s.2 := by
                rw [TemporalSeq.vertex_succ _ (by simp)]; rfl
              have hdeq : (⟨a, s :: rest⟩ : TemporalSeq V).drop 1 = ⟨s.2, rest⟩ :=
                TemporalSeq.ext (by rw [TemporalSeq.drop_head, hv1]) rfl
              rwa [hv1, hdeq] at hd
            have hrec := ih s.2 b hdrop' fun m hm ↦ hioo' (m + 1) (Nat.succ_lt_succ hm)
            calc (L.snapshotRight t).edist a b
                ≤ (L.snapshotRight t).edist a s.2 + (L.snapshotRight t).edist s.2 b :=
                  SimpleGraph.edist_triangle
              _ ≤ 1 + rest.length := add_le_add (SimpleGraph.edist_le (.cons hadj0 .nil)) hrec
              _ = ((s :: rest).length : ℕ∞) := by
                  rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_comm]
        have hd_right : (L.snapshotRight t).edist x w ≤ (r.drop l).length :=
          hwalk_gt (r.drop l).steps x w
            (by
              have heq : r.drop l = ⟨x, (r.drop l).steps⟩ := TemporalSeq.ext (r.drop_head l) rfl
              exact heq ▸ hdrop)
            hdrop_ioo
        have hd_left : L.edist i u t x ≤ (r.take l).length := L.edist_le_length htake
        have htri : L.edist i u t' w ≤ L.edist i u t x + (L.snapshotRight t).edist x w := by
          rw [L.edist_step_eq_iInf hit hlt hno u w]
          calc ⨅ z : V, (L.edist i u t z + (L.snapshot t').edist z w)
              ≤ L.edist i u t x + (L.snapshot t').edist x w := iInf_le _ x
            _ ≤ L.edist i u t x + (L.snapshotRight t).edist x w :=
                add_le_add_right (SimpleGraph.edist_anti
                  (L.snapshotRight_le_snapshot_of_no_event hlt hno)) _
        have hlen_sum : ((r.take l).length : ℕ∞) + ((r.drop l).length : ℕ∞) = L.edist i u t' w := by
          rw [← Nat.cast_add, ← TemporalSeq.length_append, r.append_take_drop l, hr.2]
        have hd_left_eq : ((r.take l).length : ℕ∞) = L.edist i u t x := by
          apply le_antisymm _ hd_left
          by_contra hgt; push Not at hgt
          have hlt_sum : L.edist i u t x + (L.snapshotRight t).edist x w < L.edist i u t' w := by
            rw [← hlen_sum]
            exact ENat.add_lt_add_of_lt_of_le
              (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hd_right) hgt hd_right
          exact not_lt_of_ge htri hlt_sum
        have hd_right_eq : ((r.drop l).length : ℕ∞) = (L.snapshotRight t).edist x w := by
          apply le_antisymm _ hd_right
          by_contra hgt; push Not at hgt
          have hlt_sum : L.edist i u t x + (L.snapshotRight t).edist x w < L.edist i u t' w := by
            rw [← hlen_sum]
            exact ENat.add_lt_add_of_le_of_lt
              (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hd_left) hd_left hgt
          exact not_lt_of_ge htri hlt_sum
        have hx_mem : x ∈ X := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [← hd_left_eq, ← hd_right_eq, hlen_sum]
        refine Set.mem_biUnion hx_mem (mem_pathConcat_iff.mpr
          ⟨r.take l, ⟨htake, hd_left_eq⟩, r.drop l, ⟨hdrop, hdrop_ioo, hd_right_eq⟩,
            r.last_take hl_le, (r.append_take_drop l).symm⟩)
    · rintro (hrA | hrB)
      · simp only [A, Set.mem_iUnion, exists_prop] at hrA
        rcases hrA with ⟨x, hx, hrA⟩
        rcases mem_pathConcat_iff.mp hrA with ⟨p, hp, q, hq, _, rfl⟩
        refine ⟨hp.1.append hq.1, ?_⟩
        rw [TemporalSeq.length_append, Nat.cast_add, hp.2, hq.2.2, (Finset.mem_filter.mp hx).2]
      · simp only [B, Set.mem_iUnion, exists_prop] at hrB
        rcases hrB with ⟨y, hy, hrB⟩
        rcases mem_pathConcat_iff.mp hrB with ⟨p, hp, q, hq, _, rfl⟩
        rw [Set.mem_singleton_iff] at hq; subst hq
        have hy' := (Finset.mem_filter.mp hy).2
        refine ⟨hp.1.append (isPath_single le_rfl le_rfl hy'.1), ?_⟩
        rw [TemporalSeq.length_append, Nat.cast_add, hp.2]
        exact hy'.2
  have ⟨hA_sl, hA_vol⟩ := pathSetVolume_finset_biUnion X A_of (fun x hx ↦ (hA_spec x hx).1) hA_disj
  have ⟨hB_sl, hB_vol⟩ := pathSetVolume_finset_biUnion Y B_of (fun y hy ↦ (hB_spec y hy).1) hB_disj
  change pathSetVolume (L.spSet i u t' w) = _
  rw [hset_eq, (pathSetVolume_union hA_sl hB_sl hAB_disj).2, hA_vol, hB_vol,
    Volume.finsetSum_congr rfl (fun x hx ↦ (hA_spec x hx).2),
    Volume.finsetSum_congr rfl (fun y hy ↦ (hB_spec y hy).2)]

/-! ### Algorithm 1 (`alg:vsp`, lines 359–395) and Theorem 1 -/

/-- Exact two-queue BFS loop (Algorithm 1, lines 374–378) computing `Dist[(t', ·)]` from
`X` (sorted `(w, distOld w)` entries) and FIFO queue `Q` on `G_{t'}`. -/
private noncomputable def vspDistLoop [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (marked : Finset V) (distNew : V → ℕ∞) (X Q : List (V × ℕ)) : V → ℕ∞ :=
  match X, Q with
  | [], [] => distNew
  | (w, d) :: X', [] =>
    if _hm : w ∈ marked then
      vspDistLoop G marked distNew X' []
    else
      let marked' := insert w marked
      let distNew' := Function.update distNew w (d : ℕ∞)
      let nbrs := ((Finset.univ.filter fun y ↦ G.Adj w y ∧ y ∉ marked').toList).map
        fun y ↦ (y, d + 1)
      vspDistLoop G marked' distNew' X' nbrs
  | [], (w, d) :: Q' =>
    if _hm : w ∈ marked then
      vspDistLoop G marked distNew [] Q'
    else
      let marked' := insert w marked
      let distNew' := Function.update distNew w (d : ℕ∞)
      let nbrs := ((Finset.univ.filter fun y ↦ G.Adj w y ∧ y ∉ marked').toList).map
        fun y ↦ (y, d + 1)
      vspDistLoop G marked' distNew' [] (Q' ++ nbrs)
  | (wx, dx) :: X', (wq, dq) :: Q' =>
    if dx ≤ dq then
      if _hm : wx ∈ marked then
        vspDistLoop G marked distNew X' ((wq, dq) :: Q')
      else
        let marked' := insert wx marked
        let distNew' := Function.update distNew wx (dx : ℕ∞)
        let nbrs := ((Finset.univ.filter fun y ↦ G.Adj wx y ∧ y ∉ marked').toList).map
          fun y ↦ (y, dx + 1)
        vspDistLoop G marked' distNew' X' (((wq, dq) :: Q') ++ nbrs)
    else
      if _hm : wq ∈ marked then
        vspDistLoop G marked distNew ((wx, dx) :: X') Q'
      else
        let marked' := insert wq marked
        let distNew' := Function.update distNew wq (dq : ℕ∞)
        let nbrs := ((Finset.univ.filter fun y ↦ G.Adj wq y ∧ y ∉ marked').toList).map
          fun y ↦ (y, dq + 1)
        vspDistLoop G marked' distNew' ((wx, dx) :: X') (Q' ++ nbrs)
termination_by (Fintype.card V - marked.card, X.length + Q.length)
decreasing_by
  all_goals
    first
    | exact Prod.Lex.right _ (by simp only [List.length_cons, List.length_nil]; omega)
    | exact Prod.Lex.left _ _ (by
        have hlt : marked.card < Fintype.card V :=
          Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h ↦ _hm (h ▸ Finset.mem_univ _))
        rw [Finset.card_insert_of_notMem _hm]; omega)

/-- Phase 1 of Algorithm 1's main loop (lines 371–378): compute `Dist[(t', ·)]` from
`distOld = Dist[(t, ·)]` using the two-queue BFS on `G_{t'}`. -/
public noncomputable def vspDistStep (L : LinkStream V) (t' : ℝ)
    (distOld : V → ℕ∞) : V → ℕ∞ :=
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableRel (L.snapshot t').Adj := Classical.decRel _
  let X0 : List (V × ℕ) :=
    ((Finset.univ.filter fun w : V ↦ distOld w ≠ ⊤).toList.map fun w ↦ (w, (distOld w).toNat))
      |>.mergeSort (fun a b ↦ a.2 ≤ b.2)
  vspDistLoop (L.snapshot t') ∅ (fun _ ↦ ⊤) X0 []

/-- Target infimum distance `D*(w) = ⨅ x, (distOld x + G.edist x w)`. -/
private noncomputable def iInfDist (G : SimpleGraph V) (distOld : V → ℕ∞) (w : V) : ℕ∞ :=
  ⨅ x : V, (distOld x + G.edist x w)

/-- Core invariant proof for `vspDistLoop`: computes `D*(w) = ⨅ x, (distOld x + G.edist x w)`. -/
private theorem vspDistLoop_eq_iInf [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (distOld : V → ℕ∞)
    (marked : Finset V) (distNew : V → ℕ∞) (X Q : List (V × ℕ)) (curMin : ℕ)
    (hXs : X.Pairwise (fun a b ↦ a.2 ≤ b.2))
    (hQs : Q.Pairwise (fun a b ↦ a.2 ≤ b.2))
    (hXmin : ∀ e ∈ X, curMin ≤ e.2)
    (hQmin : ∀ e ∈ Q, curMin ≤ e.2)
    (hQmax : ∀ e ∈ Q, e.2 ≤ curMin + 1)
    (hM : ∀ w ∈ marked, distNew w = iInfDist G distOld w ∧ iInfDist G distOld w ≤ curMin)
    (hU : ∀ w ∉ marked, distNew w = ⊤)
    (hXub : ∀ e ∈ X, iInfDist G distOld e.1 ≤ e.2)
    (hQub : ∀ e ∈ Q, iInfDist G distOld e.1 ≤ e.2)
    (hXcomp : ∀ w, w ∉ marked → ∀ d : ℕ, distOld w = d → (w, d) ∈ X)
    (hQcomp : ∀ z ∈ marked, ∀ w, w ∉ marked → G.Adj z w →
      ∀ d : ℕ, iInfDist G distOld z = d → (w, d + 1) ∈ Q) :
    vspDistLoop G marked distNew X Q = iInfDist G distOld := by
  let D : V → ℕ∞ := iInfDist G distOld
  have hpop_exact : ∀ (w : V) (d : ℕ), w ∉ marked → D w ≤ d →
      (∀ e ∈ X, d ≤ e.2) → (∀ e ∈ Q, d ≤ e.2) → D w = d := by
    intro w d hwm hDw_le hXle hQle
    apply le_antisymm hDw_le
    by_contra hlt; push Not at hlt
    have hex : ∃ x : V, distOld x + G.edist x w < d := by
      by_contra hall; push Not at hall
      exact not_lt_of_ge (le_iInf hall) hlt
    rcases hex with ⟨x, hxlt⟩
    have hx_ne : distOld x ≠ ⊤ := by
      intro h; rw [h, top_add] at hxlt; exact not_lt_of_ge le_top hxlt
    have hgx_ne : G.edist x w ≠ ⊤ := by
      intro h; rw [h, add_top] at hxlt; exact not_lt_of_ge le_top hxlt
    obtain ⟨p, hp⟩ := (SimpleGraph.reachable_of_edist_ne_top hgx_ne).exists_walk_length_eq_edist
    let dx := (distOld x).toNat
    have hdx_eq : (dx : ℕ∞) = distOld x := ENat.natCast_toNat hx_ne
    let Uset : Finset (Fin (p.length + 1)) :=
      Finset.univ.filter fun s ↦ p.getVert s.val ∉ marked
    have hUne : Uset.Nonempty :=
      ⟨⟨p.length, Nat.lt_succ_self _⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa [SimpleGraph.Walk.getVert_length] using hwm⟩⟩
    let s := Uset.min' hUne
    have hs_unm : p.getVert s.val ∉ marked := (Finset.mem_filter.mp (Finset.min'_mem Uset hUne)).2
    have hD_le : ∀ r ≤ p.length, D (p.getVert r) ≤ (dx + r : ℕ) := by
      intro r _
      calc D (p.getVert r)
          ≤ distOld x + G.edist x (p.getVert r) := iInf_le _ x
        _ ≤ (dx : ℕ∞) + (r : ℕ∞) := by
            rw [hdx_eq]
            exact add_le_add_right (le_trans (SimpleGraph.edist_le (p.take r)) (by simp)) _
        _ = (dx + r : ℕ) := (Nat.cast_add dx r).symm
    have hs_lt_d : dx + s.val < d := by
      have h1 : (dx + p.length : ℕ∞) < d := by rwa [hdx_eq, hp]
      have h2 : dx + p.length < d := by rw [← Nat.cast_add] at h1; exact Nat.cast_lt.mp h1
      have : s.val ≤ p.length := Nat.le_of_lt_succ s.isLt
      omega
    cases hs0 : s.val with
    | zero =>
      have hx_unm : x ∉ marked := by simpa [hs0, SimpleGraph.Walk.getVert_zero] using hs_unm
      have hx_in_X : (x, dx) ∈ X := hXcomp x hx_unm dx hdx_eq.symm
      have := hXle (x, dx) hx_in_X
      omega
    | succ r =>
      have hr_lt : r < p.length := by have := s.isLt; omega
      have hr_mark : p.getVert r ∈ marked := by
        by_contra hu
        have hmem : (⟨r, by omega⟩ : Fin (p.length + 1)) ∈ Uset :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
        have hle := Finset.min'_le Uset ⟨r, by omega⟩ hmem
        exact not_lt_of_ge hle (show (⟨r, by omega⟩ : Fin (p.length + 1)) < s by
          change r < s.val; omega)
      have hDr_le : D (p.getVert r) ≤ (dx + r : ℕ) := hD_le r (le_of_lt hr_lt)
      have hDr_ne : D (p.getVert r) ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top _) hDr_le
      let dr := (D (p.getVert r)).toNat
      have hdr_eq : (dr : ℕ∞) = D (p.getVert r) := ENat.natCast_toNat hDr_ne
      have hdr_le : dr ≤ dx + r := Nat.cast_le.mp (hdr_eq.symm ▸ hDr_le)
      have hadj : G.Adj (p.getVert r) (p.getVert s.val) := by
        rw [hs0]; exact p.adj_getVert_succ hr_lt
      have hq_mem : (p.getVert s.val, dr + 1) ∈ Q :=
        hQcomp (p.getVert r) hr_mark (p.getVert s.val) hs_unm hadj dr hdr_eq.symm
      have := hQle (p.getVert s.val, dr + 1) hq_mem
      omega
  have hQ_append : ∀ (Q' : List (V × ℕ)) (d : ℕ) (S_y : Finset V),
      Q'.Pairwise (fun a b ↦ a.2 ≤ b.2) →
      (∀ e ∈ Q', d ≤ e.2) →
      (∀ e ∈ Q', e.2 ≤ d + 1) →
      (Q' ++ S_y.toList.map fun y ↦ (y, d + 1)).Pairwise (fun a b ↦ a.2 ≤ b.2) ∧
      (∀ e ∈ Q' ++ S_y.toList.map fun y ↦ (y, d + 1), d ≤ e.2) ∧
      (∀ e ∈ Q' ++ S_y.toList.map fun y ↦ (y, d + 1), e.2 ≤ d + 1) := by
    intro Q' d S_y hQ's hQ'min hQ'max
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨hQ's, ?_, fun a ha b hb ↦ ?_⟩
      · rw [List.pairwise_map]
        exact List.pairwise_iff_getElem.mpr fun _ _ _ _ _ ↦ le_rfl
      · rcases List.mem_map.mp hb with ⟨y, _, rfl⟩
        exact hQ'max a ha
    · intro e he
      rcases List.mem_append.mp he with h1 | h2
      · exact hQ'min e h1
      · rcases List.mem_map.mp h2 with ⟨y, _, rfl⟩; omega
    · intro e he
      rcases List.mem_append.mp he with h1 | h2
      · exact hQ'max e h1
      · rcases List.mem_map.mp h2 with ⟨y, _, rfl⟩; exact le_rfl
  have hstep_unmarked : ∀ (w : V) (d : ℕ) (X' Q' : List (V × ℕ)),
      w ∉ marked →
      D w = d →
      curMin ≤ d →
      X'.Pairwise (fun a b ↦ a.2 ≤ b.2) →
      Q'.Pairwise (fun a b ↦ a.2 ≤ b.2) →
      (∀ e ∈ X', d ≤ e.2) →
      (∀ e ∈ Q', d ≤ e.2) →
      (∀ e ∈ Q', e.2 ≤ curMin + 1) →
      (∀ e ∈ X', D e.1 ≤ e.2) →
      (∀ e ∈ Q', D e.1 ≤ e.2) →
      (∀ v, v ∉ insert w marked → ∀ d₀ : ℕ, distOld v = d₀ → (v, d₀) ∈ X') →
      (∀ z ∈ marked, ∀ v, v ∉ insert w marked → G.Adj z v →
        ∀ d₀ : ℕ, D z = d₀ → (v, d₀ + 1) ∈ Q') →
      let marked' := insert w marked
      let distNew' := Function.update distNew w (d : ℕ∞)
      let nbrs := ((Finset.univ.filter fun y ↦ G.Adj w y ∧ y ∉ marked').toList).map
        fun y ↦ (y, d + 1)
      vspDistLoop G marked' distNew' X' (Q' ++ nbrs) = D := by
    intro w d X' Q' hwm hDw hcd hX's hQ's hX'min hQ'min hQ'max hX'ub hQ'ub hX'c hQ'c
    let marked' := insert w marked
    let distNew' := Function.update distNew w (d : ℕ∞)
    let S_y := Finset.univ.filter fun y ↦ G.Adj w y ∧ y ∉ marked'
    let nbrs := S_y.toList.map fun y ↦ (y, d + 1)
    have hQa := hQ_append Q' d S_y hQ's hQ'min (fun e he ↦ (hQ'max e he).trans (by omega))
    refine vspDistLoop_eq_iInf G distOld marked' distNew' X' (Q' ++ nbrs) d
      hX's hQa.1 hX'min hQa.2.1 hQa.2.2 ?_ ?_ hX'ub ?_ hX'c ?_
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvm
      · simp only [distNew', Function.update_self]
        exact ⟨hDw.symm, le_of_eq hDw⟩
      · have hvw : v ≠ w := fun h ↦ hwm (h ▸ hvm)
        simp only [distNew', Function.update_of_ne hvw]
        exact ⟨(hM v hvm).1, (hM v hvm).2.trans (Nat.cast_le.mpr hcd)⟩
    · intro v hv
      have hvw : v ≠ w := fun h ↦ hv (Finset.mem_insert.mpr (Or.inl h))
      have hvm : v ∉ marked := fun h ↦ hv (Finset.mem_insert_of_mem h)
      simp only [distNew', Function.update_of_ne hvw]
      exact hU v hvm
    · intro e he
      rcases List.mem_append.mp he with h1 | h2
      · exact hQ'ub e h1
      · rcases List.mem_map.mp h2 with ⟨y, hy, rfl⟩
        have hadj : G.Adj w y := (Finset.mem_filter.mp (Finset.mem_toList.mp hy)).2.1
        have hDy_le : D y ≤ D w + G.edist w y := by
          have h1 : D w + G.edist w y = ⨅ x : V, (distOld x + G.edist x w + G.edist w y) :=
            ENat.iInf_add
          rw [h1]
          refine le_iInf fun x ↦ le_trans (iInf_le _ x) ?_
          rw [add_assoc]
          exact add_le_add_right SimpleGraph.edist_triangle _
        calc D y ≤ D w + G.edist w y := hDy_le
          _ ≤ (d : ℕ∞) + 1 := by
              rw [hDw]; exact add_le_add_right (SimpleGraph.edist_le (.cons hadj .nil)) _
          _ = (d + 1 : ℕ) := by norm_cast
    · intro z hz v hv hadj d₀ hDz
      rcases Finset.mem_insert.mp hz with rfl | hzm
      · have hd₀ : d₀ = d := Nat.cast_injective (hDz.symm.trans hDw)
        subst hd₀
        refine List.mem_append_right Q' (List.mem_map.mpr ⟨v, ?_, rfl⟩)
        exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hv⟩)
      · exact List.mem_append_left nbrs (hQ'c z hzm v hv hadj d₀ hDz)
  cases X with
  | nil =>
    cases Q with
    | nil =>
      rw [vspDistLoop]
      funext w
      by_cases hwm : w ∈ marked
      · exact (hM w hwm).1
      · rw [hU w hwm]
        symm
        by_contra hne
        have hex : ∃ x : V, distOld x + G.edist x w < ⊤ := by
          by_contra hall; push Not at hall
          have : D w = ⊤ := le_antisymm le_top (le_iInf hall)
          exact hne this
        rcases hex with ⟨x, hxlt⟩
        have hx_ne : distOld x ≠ ⊤ := by intro h; rw [h, top_add] at hxlt; exact lt_irrefl _ hxlt
        have hgx_ne : G.edist x w ≠ ⊤ := by intro h; rw [h, add_top] at hxlt; exact lt_irrefl _ hxlt
        obtain ⟨p, _⟩ := (SimpleGraph.reachable_of_edist_ne_top hgx_ne).exists_walk_length_eq_edist
        let Uset : Finset (Fin (p.length + 1)) :=
          Finset.univ.filter fun s ↦ p.getVert s.val ∉ marked
        have hUne : Uset.Nonempty :=
          ⟨⟨p.length, Nat.lt_succ_self _⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simpa [SimpleGraph.Walk.getVert_length] using hwm⟩⟩
        let s := Uset.min' hUne
        have hs_unm : p.getVert s.val ∉ marked :=
          (Finset.mem_filter.mp (Finset.min'_mem Uset hUne)).2
        cases hs0 : s.val with
        | zero =>
          have hx_unm : x ∉ marked := by simpa [hs0, SimpleGraph.Walk.getVert_zero] using hs_unm
          exact List.not_mem_nil (hXcomp x hx_unm (distOld x).toNat (ENat.natCast_toNat hx_ne).symm)
        | succ r =>
          have hr_lt : r < p.length := by have := s.isLt; omega
          have hr_mark : p.getVert r ∈ marked := by
            by_contra hu
            have hle := Finset.min'_le Uset ⟨r, by omega⟩
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
            exact not_lt_of_ge hle (show (⟨r, by omega⟩ : Fin (p.length + 1)) < s by
              change r < s.val; omega)
          have hDr_ne : D (p.getVert r) ≠ ⊤ :=
            ne_top_of_le_ne_top (ENat.natCast_ne_top curMin) (hM _ hr_mark).2
          have hadj : G.Adj (p.getVert r) (p.getVert s.val) := by
            rw [hs0]; exact p.adj_getVert_succ hr_lt
          exact List.not_mem_nil (hQcomp _ hr_mark _ hs_unm hadj (D (p.getVert r)).toNat
            (ENat.natCast_toNat hDr_ne).symm)
    | cons q Q' =>
      rcases q with ⟨wq, dq⟩
      rw [vspDistLoop]
      have hQ's := (List.pairwise_cons.mp hQs).2
      have hQ'le := (List.pairwise_cons.mp hQs).1
      split_ifs with hm
      · refine vspDistLoop_eq_iInf G distOld marked distNew [] Q' curMin
          List.Pairwise.nil hQ's hXmin (fun e he ↦ hQmin e (List.mem_cons_of_mem _ he))
          (fun e he ↦ hQmax e (List.mem_cons_of_mem _ he)) hM hU hXub
          (fun e he ↦ hQub e (List.mem_cons_of_mem _ he)) hXcomp
          (fun z hz v hv hadj d₀ hDz ↦ by
            rcases List.mem_cons.mp (hQcomp z hz v hv hadj d₀ hDz) with heq | hmem
            · rcases Prod.mk.inj heq with ⟨rfl, _⟩; exact absurd hm hv
            · exact hmem)
      · have hDw : D wq = dq := hpop_exact wq dq hm (hQub (wq, dq) (List.mem_cons_self ..))
          (fun _ h ↦ by cases h) (fun e he ↦ by
            rcases List.mem_cons.mp he with rfl | h'
            · exact le_rfl
            · exact hQ'le e h')
        exact hstep_unmarked wq dq [] Q' hm hDw (hQmin (wq, dq) (List.mem_cons_self ..))
          List.Pairwise.nil hQ's (fun _ h ↦ by cases h) hQ'le
          (fun e he ↦ hQmax e (List.mem_cons_of_mem _ he)) (fun _ h ↦ by cases h)
          (fun e he ↦ hQub e (List.mem_cons_of_mem _ he))
          (fun v hv d₀ hd₀ ↦ hXcomp v (fun h ↦ hv (Finset.mem_insert_of_mem h)) d₀ hd₀)
          (fun z hz v hv hadj d₀ hDz ↦ by
            rcases List.mem_cons.mp (hQcomp z hz v (fun h ↦ hv (Finset.mem_insert_of_mem h))
              hadj d₀ hDz) with heq | hmem
            · rcases Prod.mk.inj heq with ⟨rfl, _⟩
              exact absurd (Finset.mem_insert_self v marked) hv
            · exact hmem)
  | cons x X' =>
    rcases x with ⟨wx, dx⟩
    have hX's := (List.pairwise_cons.mp hXs).2
    have hX'le := (List.pairwise_cons.mp hXs).1
    cases Q with
    | nil =>
      rw [vspDistLoop]
      split_ifs with hm
      · refine vspDistLoop_eq_iInf G distOld marked distNew X' [] curMin
          hX's List.Pairwise.nil (fun e he ↦ hXmin e (List.mem_cons_of_mem _ he))
          hQmin hQmax hM hU (fun e he ↦ hXub e (List.mem_cons_of_mem _ he)) hQub
          (fun v hv d₀ hd₀ ↦ by
            rcases List.mem_cons.mp (hXcomp v hv d₀ hd₀) with heq | hmem
            · rcases Prod.mk.inj heq with ⟨rfl, _⟩; exact absurd hm hv
            · exact hmem)
          hQcomp
      · have hDw : D wx = dx := hpop_exact wx dx hm (hXub (wx, dx) (List.mem_cons_self ..))
          (fun e he ↦ by
            rcases List.mem_cons.mp he with rfl | h'
            · exact le_rfl
            · exact hX'le e h')
          (fun _ h ↦ by cases h)
        simpa using hstep_unmarked wx dx X' [] hm hDw (hXmin (wx, dx) (List.mem_cons_self ..))
          hX's List.Pairwise.nil hX'le (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
          (fun e he ↦ hXub e (List.mem_cons_of_mem _ he)) (fun _ h ↦ by cases h)
          (fun v hv d₀ hd₀ ↦ by
            rcases List.mem_cons.mp (hXcomp v (fun h ↦ hv (Finset.mem_insert_of_mem h))
              d₀ hd₀) with heq | hmem
            · rcases Prod.mk.inj heq with ⟨rfl, _⟩
              exact absurd (Finset.mem_insert_self v marked) hv
            · exact hmem)
          (fun z hz v hv hadj d₀ hDz ↦
            hQcomp z hz v (fun h ↦ hv (Finset.mem_insert_of_mem h)) hadj d₀ hDz)
    | cons q Q' =>
      rcases q with ⟨wq, dq⟩
      have hQ's := (List.pairwise_cons.mp hQs).2
      have hQ'le := (List.pairwise_cons.mp hQs).1
      rw [vspDistLoop]
      split_ifs with hle hm hm
      · refine vspDistLoop_eq_iInf G distOld marked distNew X' ((wq, dq) :: Q') curMin
          hX's hQs (fun e he ↦ hXmin e (List.mem_cons_of_mem _ he)) hQmin hQmax hM hU
          (fun e he ↦ hXub e (List.mem_cons_of_mem _ he)) hQub
          (fun v hv d₀ hd₀ ↦ by
            rcases List.mem_cons.mp (hXcomp v hv d₀ hd₀) with heq | hmem
            · rcases Prod.mk.inj heq with ⟨rfl, _⟩; exact absurd hm hv
            · exact hmem)
          hQcomp
      · have hDw : D wx = dx := hpop_exact wx dx hm (hXub (wx, dx) (List.mem_cons_self ..))
          (fun e he ↦ by
            rcases List.mem_cons.mp he with rfl | h'
            · exact le_rfl
            · exact hX'le e h')
          (fun e he ↦ by
            rcases List.mem_cons.mp he with rfl | h'
            · exact hle
            · exact hle.trans (hQ'le e h'))
        exact hstep_unmarked wx dx X' ((wq, dq) :: Q') hm hDw
          (hXmin (wx, dx) (List.mem_cons_self ..)) hX's hQs hX'le
          (fun e he ↦ by
            rcases List.mem_cons.mp he with rfl | h'
            · exact hle
            · exact hle.trans (hQ'le e h'))
          hQmax (fun e he ↦ hXub e (List.mem_cons_of_mem _ he)) hQub
          (fun v hv d₀ hd₀ ↦ by
            rcases List.mem_cons.mp (hXcomp v (fun h ↦ hv (Finset.mem_insert_of_mem h))
              d₀ hd₀) with heq | hmem
            · rcases Prod.mk.inj heq with ⟨rfl, _⟩
              exact absurd (Finset.mem_insert_self v marked) hv
            · exact hmem)
          (fun z hz v hv hadj d₀ hDz ↦
            hQcomp z hz v (fun h ↦ hv (Finset.mem_insert_of_mem h)) hadj d₀ hDz)
      · refine vspDistLoop_eq_iInf G distOld marked distNew ((wx, dx) :: X') Q' curMin
          hXs hQ's hXmin (fun e he ↦ hQmin e (List.mem_cons_of_mem _ he))
          (fun e he ↦ hQmax e (List.mem_cons_of_mem _ he)) hM hU hXub
          (fun e he ↦ hQub e (List.mem_cons_of_mem _ he)) hXcomp
          (fun z hz v hv hadj d₀ hDz ↦ by
            rcases List.mem_cons.mp (hQcomp z hz v hv hadj d₀ hDz) with heq | hmem
            · rcases Prod.mk.inj heq with ⟨rfl, _⟩; exact absurd hm hv
            · exact hmem)
      · have hlt_q : dq ≤ dx := le_of_not_ge hle
        have hDw : D wq = dq := hpop_exact wq dq hm (hQub (wq, dq) (List.mem_cons_self ..))
          (fun e he ↦ by
            rcases List.mem_cons.mp he with rfl | h'
            · exact hlt_q
            · exact hlt_q.trans (hX'le e h'))
          (fun e he ↦ by
            rcases List.mem_cons.mp he with rfl | h'
            · exact le_rfl
            · exact hQ'le e h')
        exact hstep_unmarked wq dq ((wx, dx) :: X') Q' hm hDw
          (hQmin (wq, dq) (List.mem_cons_self ..)) hXs hQ's
          (fun e he ↦ by
            rcases List.mem_cons.mp he with rfl | h'
            · exact hlt_q
            · exact hlt_q.trans (hX'le e h'))
          hQ'le (fun e he ↦ hQmax e (List.mem_cons_of_mem _ he))
          hXub (fun e he ↦ hQub e (List.mem_cons_of_mem _ he))
          (fun v hv d₀ hd₀ ↦ hXcomp v (fun h ↦ hv (Finset.mem_insert_of_mem h)) d₀ hd₀)
          (fun z hz v hv hadj d₀ hDz ↦ by
            rcases List.mem_cons.mp (hQcomp z hz v (fun h ↦ hv (Finset.mem_insert_of_mem h))
              hadj d₀ hDz) with heq | hmem
            · rcases Prod.mk.inj heq with ⟨rfl, _⟩
              exact absurd (Finset.mem_insert_self v marked) hv
            · exact hmem)
termination_by (Fintype.card V - marked.card, X.length + Q.length)
decreasing_by
  all_goals
    first
    | exact Prod.Lex.right _ (by simp only [*, List.length_cons, List.length_nil]; omega)
    | exact Prod.Lex.left _ _ (by
        have hlt : marked.card < Fintype.card V :=
          Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h ↦ hwm (h ▸ Finset.mem_univ _))
        rw [Finset.card_insert_of_notMem hwm]; omega)

/-- Phase 1 correctness: `vspDistStep L t' (L.edist i u t) = L.edist i u t'`. -/
public theorem vspDistStep_eq_edist (L : LinkStream V) {i t t' : ℝ}
    (hit : i ≤ t) (hlt : t < t') (hno : ∀ e ∈ L.eventTimes, ¬ (t < e ∧ e < t')) (u : V) :
    L.vspDistStep t' (L.edist i u t) = L.edist i u t' := by
  classical
  let G := L.snapshot t'
  let distOld := L.edist i u t
  let Xraw : List (V × ℕ) :=
    (Finset.univ.filter fun w : V ↦ distOld w ≠ ⊤).toList.map fun w ↦ (w, (distOld w).toNat)
  let X0 : List (V × ℕ) := Xraw.mergeSort (fun a b ↦ a.2 ≤ b.2)
  have hperm : X0.Perm Xraw := List.mergeSort_perm Xraw _
  have hsort : X0.Pairwise (fun a b ↦ a.2 ≤ b.2) := by
    have h := List.pairwise_mergeSort (le := fun a b : V × ℕ ↦ decide (a.2 ≤ b.2))
      (fun a b c h1 h2 ↦ decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (fun a b ↦ by simp [le_total]) Xraw
    exact h.imp fun hab ↦ of_decide_eq_true hab
  have hstep : vspDistLoop G ∅ (fun _ ↦ ⊤) X0 [] =
      fun w ↦ ⨅ x : V, (distOld x + G.edist x w) := by
    refine vspDistLoop_eq_iInf G distOld ∅ (fun _ ↦ ⊤) X0 [] 0
      hsort List.Pairwise.nil (fun _ _ ↦ Nat.zero_le _) (fun _ h ↦ by cases h)
      (fun _ h ↦ by cases h) (fun _ h ↦ by simp at h) (fun _ _ ↦ rfl) ?_ (fun _ h ↦ by cases h)
      ?_ (fun _ h ↦ by simp at h)
    · intro e he
      rcases List.mem_map.mp (hperm.subset he) with ⟨w, hw, rfl⟩
      have hne : distOld w ≠ ⊤ := (Finset.mem_filter.mp (Finset.mem_toList.mp hw)).2
      calc ⨅ x : V, (distOld x + G.edist x w)
          ≤ distOld w + G.edist w w := iInf_le _ w
        _ = (distOld w).toNat := by simp [ENat.natCast_toNat hne]
    · intro w _ d hd
      refine hperm.symm.subset (List.mem_map.mpr ⟨w, ?_, ?_⟩)
      · exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hd]; exact ENat.natCast_ne_top d⟩)
      · simp [hd]
  change vspDistLoop G ∅ (fun _ ↦ ⊤) X0 [] = L.edist i u t'
  rw [hstep]
  funext w
  exact (L.edist_step_eq_iInf hit hlt hno u w).symm

/-- Phase 2 of Algorithm 1's main loop (lines 380–388): process all marked nodes `w` in increasing
order of `distNew w` and compute `vol[(t', w)]` via Lemma 2. -/
public noncomputable def vspVolStep (L : LinkStream V) (t t' : ℝ)
    (distOld distNew : V → ℕ∞) (volOld : V → Volume) : V → Volume :=
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableRel (L.snapshot t').Adj := Classical.decRel _
  let markedList : List V :=
    ((Finset.univ.filter fun w : V ↦ distNew w ≠ ⊤).toList).mergeSort
      (fun a b ↦ (distNew a).toNat ≤ (distNew b).toNat)
  markedList.foldl (fun (volAcc : V → Volume) (w : V) ↦
    let X : Finset V := Finset.univ.filter fun x ↦
      distOld x + (L.snapshotRight t).edist x w = distNew w
    let Y : Finset V := Finset.univ.filter fun y ↦
      (L.snapshot t').Adj y w ∧ distNew y + 1 = distNew w
    let termX := Volume.finsetSum X fun x ↦ (volOld x).mul (L.openSpVolume t t' x w)
    let termY := Volume.finsetSum Y fun y ↦ volAcc y
    Function.update volAcc w (termX.add termY))
    (fun _ ↦ Volume.zero)

/-- Phase 2 correctness: given exact `distOld`, `distNew`, and `volOld`, `vspVolStep` produces
`L.spVolume i u t'`. -/
public theorem vspVolStep_eq_spVolume (L : LinkStream V) {i t t' : ℝ}
    (hit : i ≤ t) (hlt : t < t') (hno : ∀ e ∈ L.eventTimes, ¬ (t < e ∧ e < t')) (u : V) :
    L.vspVolStep t t' (L.edist i u t) (L.edist i u t') (L.spVolume i u t) =
      L.spVolume i u t' := by
  classical
  let distOld := L.edist i u t
  let distNew := L.edist i u t'
  let volOld := L.spVolume i u t
  let markedRaw : List V := (Finset.univ.filter fun w : V ↦ distNew w ≠ ⊤).toList
  let markedList : List V :=
    markedRaw.mergeSort (fun a b ↦ (distNew a).toNat ≤ (distNew b).toNat)
  have hperm : markedList.Perm markedRaw := List.mergeSort_perm markedRaw _
  have hsort : markedList.Pairwise (fun a b ↦ (distNew a).toNat ≤ (distNew b).toNat) := by
    have h := List.pairwise_mergeSort
      (le := fun a b : V ↦ decide ((distNew a).toNat ≤ (distNew b).toNat))
      (fun a b c h1 h2 ↦ decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (fun a b ↦ by simp [le_total]) markedRaw
    exact h.imp fun hab ↦ of_decide_eq_true hab
  let stepFn : (V → Volume) → V → (V → Volume) := fun volAcc w ↦
    let X : Finset V := Finset.univ.filter fun x ↦
      distOld x + (L.snapshotRight t).edist x w = distNew w
    let Y : Finset V := Finset.univ.filter fun y ↦
      (L.snapshot t').Adj y w ∧ distNew y + 1 = distNew w
    let termX := Volume.finsetSum X fun x ↦ (volOld x).mul (L.openSpVolume t t' x w)
    let termY := Volume.finsetSum Y fun y ↦ volAcc y
    Function.update volAcc w (termX.add termY)
  have hfold : ∀ (done todo : List V) (volAcc : V → Volume),
      (done ++ todo).Perm markedRaw →
      (done ++ todo).Pairwise (fun a b ↦ (distNew a).toNat ≤ (distNew b).toNat) →
      (∀ w ∈ done, volAcc w = L.spVolume i u t' w) →
      (∀ w ∉ done, volAcc w = Volume.zero) →
      todo.foldl stepFn volAcc = L.spVolume i u t' := by
    intro done todo
    induction todo generalizing done with
    | nil =>
      intro volAcc hpm _ hdone hnotdone
      funext w
      by_cases hw : distNew w ≠ ⊤
      · have hmem : w ∈ done := by
          have : w ∈ done ++ [] := hpm.symm.subset
            (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩))
          simpa using this
        exact hdone w hmem
      · push Not at hw
        have hnot : w ∉ done := by
          intro hm
          have hmem : w ∈ markedRaw := hpm.subset (List.mem_append_left [] hm)
          exact (Finset.mem_filter.mp (Finset.mem_toList.mp hmem)).2 hw
        have hnr : ¬ L.Reachable i u t' w := fun hr ↦
          (L.edist_ne_top_iff_reachable i u t' w).mpr hr hw
        have hemp : L.spSet i u t' w = ∅ := by
          ext p; rw [L.mem_spSet_iff]; simp only [Set.mem_empty_iff_false, iff_false]
          exact fun hp ↦ hnr ⟨p, hp.1⟩
        simp only [List.foldl_nil]
        rw [hnotdone w hnot, spVolume_eq_pathSetVolume, hemp, pathSetVolume_empty]
    | cons w rest ih =>
      intro volAcc hpm hpw hdone hnotdone
      have hnd : (done ++ w :: rest).Nodup := hpm.nodup_iff.mpr (Finset.nodup_toList _)
      have hw_raw : w ∈ markedRaw := hpm.subset (List.mem_append_right done (List.mem_cons_self ..))
      have hw_ne : distNew w ≠ ⊤ := (Finset.mem_filter.mp (Finset.mem_toList.mp hw_raw)).2
      have hw_reach : L.Reachable i u t' w := (L.edist_ne_top_iff_reachable i u t' w).mp hw_ne
      have hw_not_done : w ∉ done := by
        intro hmem
        have := List.nodup_append.mp hnd
        exact this.2.2 w hmem w (List.mem_cons_self ..) rfl
      have hval_w : stepFn volAcc w w = L.spVolume i u t' w := by
        simp only [stepFn, Function.update_self]
        rw [L.volume_sp_step hit hlt hno u w hw_reach]
        congr 1
        refine Volume.finsetSum_congr rfl fun y hy ↦ ?_
        have hy_eq : distNew y + 1 = distNew w := (Finset.mem_filter.mp hy).2.2
        have hy_ne : distNew y ≠ ⊤ := by
          intro h; rw [h, top_add] at hy_eq; exact hw_ne hy_eq.symm
        have hy_lt : (distNew y).toNat < (distNew w).toNat := by
          have : ((distNew y).toNat + 1 : ℕ) = (distNew w).toNat := by
            have h1 : (((distNew y).toNat + 1 : ℕ) : ℕ∞) = ((distNew w).toNat : ℕ∞) := by
              rw [Nat.cast_add, Nat.cast_one, ENat.natCast_toNat hy_ne, ENat.natCast_toNat hw_ne]
              exact hy_eq
            exact Nat.cast_injective h1
          omega
        have hy_mem : y ∈ done ++ w :: rest := hpm.symm.subset
          (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_ne⟩))
        have hy_done : y ∈ done := by
          rcases List.mem_append.mp hy_mem with hd | hwr
          · exact hd
          · rcases List.mem_cons.mp hwr with rfl | hrest
            · exact absurd hy_lt (lt_irrefl _)
            · have hpw_wr := (List.pairwise_append.mp hpw).2.1
              have hle := (List.pairwise_cons.mp hpw_wr).1 y hrest
              omega
        exact hdone y hy_done
      have hpm' : ((done ++ [w]) ++ rest).Perm markedRaw := by simpa [List.append_assoc] using hpm
      have hpw' : ((done ++ [w]) ++ rest).Pairwise
          (fun a b ↦ (distNew a).toNat ≤ (distNew b).toNat) := by
        simpa [List.append_assoc] using hpw
      refine ih (done ++ [w]) (stepFn volAcc w) hpm' hpw' ?_ ?_
      · intro z hz
        rcases List.mem_append.mp hz with hzd | hzw
        · have hne : z ≠ w := fun h ↦ hw_not_done (h ▸ hzd)
          simpa [stepFn, Function.update_of_ne hne] using hdone z hzd
        · rw [List.mem_singleton.mp hzw]
          exact hval_w
      · intro z hz
        have hne : z ≠ w := fun h ↦ hz (List.mem_append_right done (List.mem_singleton.mpr h))
        have hzd : z ∉ done := fun h ↦ hz (List.mem_append_left [w] h)
        simpa [stepFn, Function.update_of_ne hne] using hnotdone z hzd
  change markedList.foldl stepFn (fun _ ↦ Volume.zero) = L.spVolume i u t'
  exact hfold [] markedList (fun _ ↦ Volume.zero) hperm hsort (fun _ h ↦ by cases h) (fun _ _ ↦ rfl)

/-- Main loop of Algorithm 1 (lines 369–389): advance `(dist, vol)` along consecutive pairs of
times `(t, t')` in `ts`. -/
public noncomputable def vspAlgoLoop (L : LinkStream V) :
    List ℝ → (V → ℕ∞) → (V → Volume) → V → Volume
  | [], _, vol => vol
  | [_], _, vol => vol
  | t :: t' :: rest, dist, vol =>
    let dist' := L.vspDistStep t' dist
    let vol' := L.vspVolStep t t' dist dist' vol
    L.vspAlgoLoop (t' :: rest) dist' vol'

/-- Algorithm 1 (`alg:vsp`, `main.tex:359-395`): compute `|SP((i, u), (j, v))|`. -/
public noncomputable def vspAlgo (L : LinkStream V)
    (i : ℝ) (u : V) (j : ℝ) (v : V) : Volume :=
  let _ : Decidable (i ≤ j) := Classical.propDecidable _
  if i ≤ j then
    let dist0 : V → ℕ∞ := fun w ↦ (L.snapshot i).edist u w
    let vol0 : V → Volume := fun w ↦ ⟨(L.spCountAt i u w : ℝ), 0⟩
    L.vspAlgoLoop (L.vspTimes i j) dist0 vol0 v
  else
    Volume.zero

/-- Theorem 1 (`main.tex:397-406`): for any two temporal nodes `(i, u)` and `(j, v)`,
Algorithm 1 (`vspAlgo`) computes the volume `|SP((i, u), (j, v))|`. -/
public theorem vspAlgo_eq_spVolume (L : LinkStream V)
    (i : ℝ) (u : V) (j : ℝ) (v : V) :
    L.vspAlgo i u j v = L.spVolume i u j v := by
  classical
  unfold vspAlgo
  by_cases hij : i ≤ j
  · simp only [hij, ↓reduceIte]
    have hloop : ∀ (ts : List ℝ) (t0 : ℝ),
        ts.Pairwise (· < ·) →
        (∀ r (hr : r + 1 < ts.length),
          ∀ e ∈ L.eventTimes, ¬ (ts[r]'(by omega) < e ∧ e < ts[r + 1]'hr)) →
        (∀ t ∈ ts, i ≤ t) →
        (h : ts ≠ []) →
        ts.head h = t0 →
        L.vspAlgoLoop ts (L.edist i u t0) (L.spVolume i u t0) =
          L.spVolume i u (ts.getLast h) := by
      intro ts
      induction ts with
      | nil => intro _ _ _ _ h _; exact absurd rfl h
      | cons t rest ih =>
        intro t0 hpw hno hge _ hhd
        simp only [List.head_cons] at hhd; subst hhd
        cases rest with
        | nil => rfl
        | cons t' rest' =>
          have hlt : t < t' := (List.pairwise_cons.mp hpw).1 t' (List.mem_cons_self ..)
          have hno0 : ∀ e ∈ L.eventTimes, ¬ (t < e ∧ e < t') := hno 0 (by simp)
          have hit : i ≤ t := hge t (List.mem_cons_self ..)
          simp only [vspAlgoLoop]
          rw [L.vspDistStep_eq_edist hit hlt hno0 u, L.vspVolStep_eq_spVolume hit hlt hno0 u]
          exact ih t' (List.pairwise_cons.mp hpw).2
            (fun r hr ↦ hno (r + 1) (Nat.succ_lt_succ hr))
            (fun x hx ↦ hge x (List.mem_cons_of_mem _ hx))
            (List.cons_ne_nil t' rest') rfl
    have hinit_d : (fun w ↦ (L.snapshot i).edist u w) = L.edist i u i := by
      funext w; exact (L.edist_self_eq_snapshot_edist i u w).symm
    have hinit_v : (fun w ↦ (⟨(L.spCountAt i u w : ℝ), 0⟩ : Volume)) = L.spVolume i u i := by
      funext w; exact (L.spVolume_self_eq i u w).symm
    rw [hinit_d, hinit_v]
    have hres := hloop (L.vspTimes i j) i (L.vspTimes_pairwise_lt i j)
      (fun r hr ↦ L.vspTimes_no_event_between hij hr)
      (fun t ht ↦ (L.vspTimes_mem_Icc hij ht).1)
      (L.vspTimes_ne_nil i j) (L.vspTimes_head hij)
    rw [L.vspTimes_getLast hij] at hres
    exact congrFun hres v
  · simp only [hij, ↓reduceIte]
    have hemp : L.spSet i u j v = ∅ := by
      ext p; rw [L.mem_spSet_iff]; simp only [Set.mem_empty_iff_false, iff_false]
      exact fun hp ↦ hij hp.1.1
    rw [spVolume_eq_pathSetVolume, hemp, pathSetVolume_empty]

end LinkStream

end Papers.arxiv_2102_06543
