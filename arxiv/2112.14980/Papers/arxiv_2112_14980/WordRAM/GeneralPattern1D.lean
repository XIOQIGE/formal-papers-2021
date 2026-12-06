module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aya Bernstine, Yehonatan Mizrahi,
   "Efficiently Enumerating Scaled Copies of Point Set Patterns", arXiv:2112.14980v1,
   https://arxiv.org/abs/2112.14980. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14980.WordRAM.GeneralPattern1DSweep

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Pattern Enumeration in Dimension `d = 1` (Theorem 3.2, `d = 1` Case)

This module proves Theorem 3.2 (`main.tex:99–101, 294–296`) in dimension `d = 1` by combining the
`O_Q(n)`-per-anchor multi-pointer sweep (`GeneralPattern1DSweep.lean`) with the deterministic
Word-RAM `StreamingEnumerator` infrastructure (`Streaming.lean`).

## Main results

* `theorem_scaled_copies_1d`: enumerates all positively scaled copies of any full-dimensional finite
  rational pattern `Q ⊂ ℝ¹` in any distinct `n`-point integer set `P ⊂ ℤ¹` with zero duplicates in
  `O_Q(n²)` deterministic Word-RAM time and `O_Q(n)` space.
-/

public section

namespace Papers.arxiv_2112_14980

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### Batch Loop Induction and Headline `d = 1` Enumeration Theorem -/

private theorem pat1D_run_batches {w : ℕ} {Q : Finset (Fin 1 → ℚ)} (F : Pattern1D Q)
    {P : List (Fin 1 → ℤ)} {b : ℕ}
    (hn : 2 ≤ P.length)
    (hb2 : 2 + P.length ≤ b)
    (hfit : Fits w (b + p1dAllocSz F.offs.length P.length + 40))
    (h2sn : Fits w (2 * F.offs.length * P.length + 2)) :
    ∀ k i (s : Memory.State),
      i + (k + 1) = P.length →
      s.frontier = b + p1dAllocSz F.offs.length P.length →
      Memory.WellFormed w s →
      (hord_lt : ∀ u < P.length, s.mem (p1dOrd b + u) < P.length) →
      (∀ p q (hpq : p < q) (hq : q < P.length),
        (P[s.mem (p1dOrd b + p)]'(hord_lt p (lt_trans hpq hq))) 0 <
          (P[s.mem (p1dOrd b + q)]'(hord_lt q hq)) 0) →
      (∀ p (hp : p < P.length), s.mem (2 + p) = Signed.encode ((P[p]'hp) 0)) →
      (∀ m (hm : m < F.offs.length), s.mem (p1dOffs b P.length + m) = F.offs[m]) →
      (∀ p < P.length, ∀ q < P.length,
        Fits w (s.mem (2 + p) + s.mem (2 + q) + 3) ∧
        Fits w (F.span * (s.mem (2 + p) + s.mem (2 + q) + 3) + 2)) →
      ∃ batches cost,
        MemoryBatchRun (pat1DStepProg F.offs.length F.span) Pat1DCursor.done Pat1DCursor.outBuf
          (Pat1DStepSafe F.offs.length F.span) (fun c _ ↦ 2 * F.offs.length * c.n) w
          ⟨0, p1dOut b F.offs.length P.length, b, P.length, i⟩ s
          batches cost (b + p1dAllocSz F.offs.length P.length) ∧
        cost ≤ (k + 1) * (24 * F.offs.length * P.length + 2 * F.offs.length + 10) ∧
        decodeEnumeratedSets F.offs.length P batches =
          ((List.range (k + 1)).map (fun d ↦ i + d)).flatMap (fun i' ↦
            ((List.range (P.length - (i' + 1))).map (fun d ↦ i' + 1 + d)).flatMap
              (decoded1DRow F P (fun u ↦ s.mem (p1dOrd b + u)) i')) := by
  intro k
  induction k with
  | zero =>
    intro i s hik hfr hwf hord_lt hord_mono hin hoffs hxF
    set n := P.length with hn_def; set slen := F.offs.length with hslen_def
    have hs_pos : 0 < slen := by rw [hslen_def, F.offs_length]; have := F.xs_len_ge; omega
    let c : Pat1DCursor := ⟨0, p1dOut b slen n, b, n, i⟩
    obtain ⟨hsafe, hval, hres_c, hmod_c, hdvd_c, hdec_c, hc_c⟩ :=
      pat1DSweep_spec F (i := i) hn (by omega) hord_lt hord_mono hin hoffs hb2 (by rw [hfr]) hwf
        hfit h2sn hxF
    let s' := (Memory.spec 0).clientState s (pat1DStepProg slen F.span c)
    have hfr' : s'.frontier = b + p1dAllocSz slen n := hmod_c.1.trans hfr
    have hnot_lt : ¬ (i + 1 < P.length) := by omega
    have hres_done : (Memory.spec 0).clientResult s (pat1DStepProg slen F.span c) =
        ⟨1, p1dOut b slen n, b, n, i + 1⟩ := by
      rw [hres_c]; simp only [hnot_lt, ↓reduceIte]; rfl
    have hc_c' : memoryCost (pat1DStepProg slen F.span c) s ≤ 20 * slen * n + 2 * slen + 6 := hc_c
    have hstep := MemoryBatchRun.step (stepProg := pat1DStepProg slen F.span)
      (doneOf := Pat1DCursor.done) (outBufOf := Pat1DCursor.outBuf)
      (safeStep := Pat1DStepSafe slen F.span) (workStep := fun c _ ↦ 2 * slen * c.n) (w := w)
      (c := c) (s := s) rfl hsafe hval (.done (by rw [hres_done]; exact Nat.one_ne_zero))
    rw [hres_done, hfr', max_self] at hstep
    refine ⟨_, _, hstep, ?_, ?_⟩
    · dsimp only [c]; nlinarith
    · rw [decodeEnumeratedSets_cons hs_pos P hdvd_c, decodeEnumeratedSets_nil, List.append_nil,
        hdec_c]; simp [hn_def]
  | succ k ih =>
    intro i s hik hfr hwf hord_lt hord_mono hin hoffs hxF
    set n := P.length with hn_def; set slen := F.offs.length with hslen_def
    have hs_pos : 0 < slen := by rw [hslen_def, F.offs_length]; have := F.xs_len_ge; omega
    let c : Pat1DCursor := ⟨0, p1dOut b slen n, b, n, i⟩
    obtain ⟨hsafe, hval, hres_c, hmod_c, hdvd_c, hdec_c, hc_c⟩ :=
      pat1DSweep_spec F (i := i) hn (by omega) hord_lt hord_mono hin hoffs hb2 (by rw [hfr]) hwf
        hfit h2sn hxF
    let s' := (Memory.spec 0).clientState s (pat1DStepProg slen F.span c)
    have hfr' : s'.frontier = b + p1dAllocSz slen n := hmod_c.1.trans hfr
    have hi1 : i + 1 < P.length := by omega
    have hres_cont : (Memory.spec 0).clientResult s (pat1DStepProg slen F.span c) =
        ⟨0, p1dOut b slen n, b, n, i + 1⟩ := by
      rw [hres_c]; simp only [hi1, ↓reduceIte]; rfl
    have hs'_ord : ∀ u < n, s'.mem (p1dOrd b + u) = s.mem (p1dOrd b + u) := fun u hu ↦
      hmod_c.2 _ (Or.inl (by rw [p1dOrd_addr]; simp only [p1dPtrs_addr]; omega))
        (Or.inl (by rw [p1dOrd_addr]; simp only [p1dOut_addr]; omega))
    have hs'_in : ∀ p (hp : p < n), s'.mem (2 + p) = s.mem (2 + p) := fun p hp ↦
      hmod_c.2 _ (Or.inl (by simp only [p1dPtrs_addr]; omega))
        (Or.inl (by simp only [p1dOut_addr]; omega))
    have hs'_off : ∀ m (hm : m < slen), s'.mem (p1dOffs b n + m) = F.offs[m]'(hslen_def ▸ hm) :=
      fun m hm ↦ by
        rw [hmod_c.2 _ (Or.inl (by simp only [p1dOffs_addr, p1dPtrs_addr]; omega))
          (Or.inl (by simp only [p1dOffs_addr]; omega))]
        exact hoffs m (hslen_def ▸ hm)
    obtain ⟨restB, restC, hrest_run, hrest_c, hrest_dec⟩ := ih (i + 1) s' (by omega) hfr'
      (wellFormed_clientState _ hwf hval)
      (fun u hu ↦ by rw [hs'_ord u hu]; exact hord_lt u hu)
      (fun p q hpq hq ↦ by
        have hpq_n : p < n := lt_trans hpq (hn_def ▸ hq)
        have hq_n : q < n := hn_def ▸ hq
        have hp_lt : s'.mem (p1dOrd b + p) < P.length := by
          rw [hs'_ord p hpq_n]; exact hord_lt p hpq_n
        have hq_lt : s'.mem (p1dOrd b + q) < P.length := by
          rw [hs'_ord q hq_n]; exact hord_lt q hq_n
        have hpt1 : P[s'.mem (p1dOrd b + p)]'hp_lt = P[s.mem (p1dOrd b + p)]'(hord_lt p hpq_n) := by
          congr 1; exact hs'_ord p hpq_n
        have hpt2 : P[s'.mem (p1dOrd b + q)]'hq_lt = P[s.mem (p1dOrd b + q)]'(hord_lt q hq_n) := by
          congr 1; exact hs'_ord q hq_n
        rw [hpt1, hpt2]; exact hord_mono p q hpq hq)
      (fun p hp ↦ by rw [hs'_in p hp]; exact hin p hp) hs'_off
      (fun p hp q hq ↦ by rw [hs'_in p hp, hs'_in q hq]; exact hxF p hp q hq)
    have hc_c' : memoryCost (pat1DStepProg slen F.span c) s ≤ 20 * slen * n + 2 * slen + 6 := hc_c
    have hrest_c' : restC ≤ (k + 1) * (24 * slen * n + 2 * slen + 10) := hrest_c
    have hstep := MemoryBatchRun.step (stepProg := pat1DStepProg slen F.span)
      (doneOf := Pat1DCursor.done) (outBufOf := Pat1DCursor.outBuf)
      (safeStep := Pat1DStepSafe slen F.span) (workStep := fun c _ ↦ 2 * slen * c.n) (w := w)
      (c := c) (s := s) rfl hsafe hval (by rw [hres_cont]; exact hrest_run)
    rw [hres_cont, hfr', max_self] at hstep
    refine ⟨_, _, hstep, ?_, ?_⟩
    · dsimp only [c]; nlinarith
    · rw [decodeEnumeratedSets_cons hs_pos P hdvd_c, hdec_c, hrest_dec]
      conv_rhs =>
        rw [List.range_succ_eq_map, List.map_cons, List.flatMap_cons, Nat.add_zero]
      congr 1; rw [List.map_map, List.flatMap_map, List.flatMap_map]
      apply List.flatMap_congr; intro d hd; rw [List.mem_range] at hd
      change ((List.range (P.length - (i + 1 + d + 1))).map (fun e ↦ i + 1 + d + 1 + e)).flatMap
          (decoded1DRow F P (fun u ↦ s'.mem (p1dOrd b + u)) (i + 1 + d)) =
        ((List.range (P.length - (i + (d + 1) + 1))).map (fun e ↦ i + (d + 1) + 1 + e)).flatMap
          (decoded1DRow F P (fun u ↦ s.mem (p1dOrd b + u)) (i + (d + 1)))
      rw [show i + (d + 1) = i + 1 + d by omega]
      apply List.flatMap_congr; intro j hj; rcases List.mem_map.mp hj with ⟨e, he, rfl⟩
      rw [List.mem_range] at he; rw [decoded1DRow_eq, decoded1DRow_eq]
      simp only [hs'_ord _ (show i + 1 + d < n by omega),
        hs'_ord _ (show i + 1 + d + 1 + e < n by omega)]
      have hi_lt : i + 1 + d < P.length := by omega
      have hj_lt : i + 1 + d + 1 + e < P.length := by omega
      have h1 : s.mem (p1dOrd b + (i + 1 + d)) < P.length := hord_lt _ hi_lt
      have h2 : s.mem (p1dOrd b + (i + 1 + d + 1 + e)) < P.length := hord_lt _ hj_lt
      have h1' : s'.mem (p1dOrd b + (i + 1 + d)) = s.mem (p1dOrd b + (i + 1 + d)) :=
        hs'_ord _ (by omega)
      have h2' : s'.mem (p1dOrd b + (i + 1 + d + 1 + e)) =
          s.mem (p1dOrd b + (i + 1 + d + 1 + e)) := hs'_ord _ (by omega)
      have hget : ∀ {a b : ℕ} (ha : a < P.length) (hb : b < P.length), a = b → P[a]'ha = P[b]'hb :=
        fun _ _ h ↦ by subst h; rfl
      have hp1 : P[s'.mem (p1dOrd b + (i + 1 + d))]'(h1'.symm ▸ h1) =
          P[s.mem (p1dOrd b + (i + 1 + d))]'h1 := hget _ _ h1'
      have hp2 : P[s'.mem (p1dOrd b + (i + 1 + d + 1 + e))]'(h2'.symm ▸ h2) =
          P[s.mem (p1dOrd b + (i + 1 + d + 1 + e))]'h2 := hget _ _ h2'
      simp only [hi_lt, hj_lt, h1, h2, and_self, ↓reduceDIte]
      refine if_congr ?_ (by rw [hp1, hp2]) rfl
      constructor <;> intro hall m hm <;> obtain ⟨p, hp, hp', hmul⟩ := hall m hm
      · have hpp : P[s'.mem (p1dOrd b + p)]'hp' = P[s.mem (p1dOrd b + p)]'(hs'_ord p hp ▸ hp') :=
          hget _ _ (hs'_ord p hp)
        exact ⟨p, hp, hs'_ord p hp ▸ hp', by rw [← hpp, ← hp1, ← hp2]; exact hmul⟩
      · have hpp : P[s'.mem (p1dOrd b + p)]'((hs'_ord p hp).symm ▸ hp') =
            P[s.mem (p1dOrd b + p)]'hp' := hget _ _ (hs'_ord p hp)
        exact ⟨p, hp, (hs'_ord p hp).symm ▸ hp', by rw [hpp, hp1, hp2]; exact hmul⟩

private theorem pat1D_flat_nodup_and_eq {Q : Finset (Fin 1 → ℚ)} (F : Pattern1D Q)
    {P : List (Fin 1 → ℤ)} {ord : ℕ → ℕ} (hnd : P.Nodup)
    (hord_lt : ∀ u < P.length, ord u < P.length)
    (hord_inj : ∀ u < P.length, ∀ v < P.length, ord u = ord v → u = v)
    (hord_surj : ∀ p < P.length, ∃ u < P.length, ord u = p)
    (hord_mono : ∀ p q (hpq : p < q) (hq : q < P.length),
      (P[ord p]'(hord_lt p (lt_trans hpq hq))) 0 < (P[ord q]'(hord_lt q hq)) 0) :
    let flat := ((List.range P.length).map (fun d ↦ 0 + d)).flatMap (fun i' ↦
      ((List.range (P.length - (i' + 1))).map (fun d ↦ i' + 1 + d)).flatMap
        (decoded1DRow F P ord i'))
    flat.Nodup ∧ flat.toFinset = scaledCopiesIn (embedRatSet Q) (embedIntSet P.toFinset) := by
  intro flat
  have hpair_nd : ∀ (l : List ℕ) (f : ℕ → List (Finset (EuclideanSpace ℝ (Fin 1)))),
      l.Nodup → (∀ a ∈ l, (f a).Nodup) →
      (∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ S, S ∈ f a → S ∉ f b) → (l.flatMap f).Nodup := by
    intro l f hl hfn hdisj; induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hl; rw [List.flatMap_cons, List.nodup_append]
      refine ⟨hfn a (by simp), ih hl.2 (fun b hb ↦ hfn b (by simp [hb]))
        (fun b hb c hc hne ↦ hdisj b (by simp [hb]) c (by simp [hc]) hne), ?_⟩
      intro x hxa y hyt hxy; subst hxy
      rcases List.mem_flatMap.mp hyt with ⟨b, hbt, hxb⟩
      exact hdisj a (by simp) b (by simp [hbt]) (fun h ↦ hl.1 (h ▸ hbt)) x hxa hxb
  have hrow_mem : ∀ i' j' S (hi' : i' < P.length) (hj' : j' < P.length),
      S ∈ decoded1DRow F P ord i' j' →
      S = scaledCopy1D F ((P[ord i']'(hord_lt i' hi')) 0) ((P[ord j']'(hord_lt j' hj')) 0) := by
    intro i' j' S hi' hj' hS; rw [decoded1DRow_eq] at hS
    simp only [hi', hj', hord_lt i' hi', hord_lt j' hj', and_self, ↓reduceDIte] at hS
    split_ifs at hS
    · exact List.mem_singleton.mp hS
    · simp at hS
  have hidx_eq : ∀ u v (hu : u < P.length) (hv : v < P.length),
      (P[ord u]'(hord_lt u hu)) 0 = (P[ord v]'(hord_lt v hv)) 0 → u = v := fun u v hu hv h0 ↦ by
    have hpt : P[ord u]'(hord_lt u hu) = P[ord v]'(hord_lt v hv) := by
      funext ax; fin_cases ax; exact h0
    exact hord_inj u hu v hv ((List.Nodup.getElem_inj_iff hnd).mp hpt)
  refine ⟨?_, ?_⟩
  · apply hpair_nd
    · exact List.nodup_range.map (fun _ _ h ↦ by omega)
    · intro i' hi'; rcases List.mem_map.mp hi' with ⟨d, hd, rfl⟩; rw [List.mem_range] at hd
      apply hpair_nd
      · exact List.nodup_range.map (fun _ _ h ↦ by omega)
      · exact fun j' _ ↦ by rw [decoded1DRow_eq]; split_ifs <;> simp
      · intro j1 hj1 j2 hj2 hne S hS1 hS2
        rcases List.mem_map.mp hj1 with ⟨e1, he1, rfl⟩; rcases List.mem_map.mp hj2 with ⟨e2, he2,
          rfl⟩
        rw [List.mem_range] at he1 he2
        have h1 := hrow_mem (0 + d) (0 + d + 1 + e1) S (by omega) (by omega) hS1
        have h2 := hrow_mem (0 + d) (0 + d + 1 + e2) S (by omega) (by omega) hS2
        have ⟨_, hx1⟩ := scaledCopy1D_injective F
          (hord_mono (0 + d) (0 + d + 1 + e1) (by omega) (by omega))
          (hord_mono (0 + d) (0 + d + 1 + e2) (by omega) (by omega)) (h1.symm.trans h2)
        exact hne (hidx_eq _ _ (by omega) (by omega) hx1)
    · intro i1 hi1 i2 hi2 hne S hS1 hS2
      rcases List.mem_map.mp hi1 with ⟨d1, hd1, rfl⟩; rcases List.mem_map.mp hi2 with ⟨d2, hd2, rfl⟩
      rw [List.mem_range] at hd1 hd2
      rcases List.mem_flatMap.mp hS1 with ⟨j1, hj1, hSj1⟩
      rcases List.mem_flatMap.mp hS2 with ⟨j2, hj2, hSj2⟩
      rcases List.mem_map.mp hj1 with ⟨e1, he1, rfl⟩; rcases List.mem_map.mp hj2 with ⟨e2, he2, rfl⟩
      rw [List.mem_range] at he1 he2
      have h1 := hrow_mem (0 + d1) (0 + d1 + 1 + e1) S (by omega) (by omega) hSj1
      have h2 := hrow_mem (0 + d2) (0 + d2 + 1 + e2) S (by omega) (by omega) hSj2
      have ⟨hx0, _⟩ := scaledCopy1D_injective F
        (hord_mono (0 + d1) (0 + d1 + 1 + e1) (by omega) (by omega))
        (hord_mono (0 + d2) (0 + d2 + 1 + e2) (by omega) (by omega)) (h1.symm.trans h2)
      exact hne (hidx_eq _ _ (by omega) (by omega) hx0)
  · ext S
    rw [List.mem_toFinset, mem_scaledCopiesIn_1d_iff F hord_lt hord_surj hord_mono]
    simp only [flat, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i', ⟨d, hd, rfl⟩, j', ⟨e, he, rfl⟩, hS⟩
      have hi' : 0 + d < P.length := by omega
      have hj' : 0 + d + 1 + e < P.length := by omega
      rw [decoded1DRow_eq] at hS
      split_ifs at hS with h1 hall
      · rw [List.mem_singleton] at hS
        exact ⟨0 + d, hi', 0 + d + 1 + e, hj', by omega, hS, fun m hm ↦
          let ⟨p, hp, _, hmul⟩ := hall m hm; ⟨p, hp, hmul⟩⟩
      · simp at hS
      · simp at hS
    · rintro ⟨i', hi', j', hj', hij, rfl, hall⟩
      refine ⟨i', ⟨i', hi', by omega⟩, j', ⟨j' - (i' + 1), by omega, by omega⟩, ?_⟩
      rw [decoded1DRow_eq]
      have hall' : ∀ m (hm : m < F.offs.length), ∃ p < P.length, ∃ hp : ord p < P.length,
          F.span * ((P[ord p]'hp) 0 - (P[ord i']'(hord_lt i' hi')) 0).toNat =
            F.offs[m] * ((P[ord j']'(hord_lt j' hj')) 0 - (P[ord i']'(hord_lt i' hi')) 0).toNat :=
        fun m hm ↦ let ⟨p, hp, hmul⟩ := hall m hm; ⟨p, hp, hord_lt p hp, hmul⟩
      simp only [hi', hj', hord_lt i' hi', hord_lt j' hj', and_self, ↓reduceDIte, hall',
        implies_true, ↓reduceIte]
      exact List.mem_singleton.mpr rfl

/-- **Theorem 3.2 (`d = 1` case; `main.tex:99–101, 294–296`)**: For every full-dimensional finite
rational pattern `Q ⊂ ℝ¹`, there exists a deterministic Word-RAM `StreamingEnumerator` that
enumerates every positively scaled copy of `Q` in any distinct `n`-point integer set `P ⊂ ℤ¹`
with zero duplicates in `O_Q(n²)` (`= O_Q(n · intRoot 1 n + 1)`) time and `O_Q(n)` space. -/
theorem theorem_scaled_copies_1d
    (Q : Finset (Fin 1 → ℚ))
    (hQ : IsFullDimensional (embedRatSet Q)) :
    ∃ (r Cw Ctime Cspace : ℕ) (E : StreamingEnumerator r),
      ∀ (P : List (Fin 1 → ℤ)) (w : ℕ),
        P.Nodup →
        Fits w (Cw * (P.length + maxCoordMag P + 1)) →
        ∃ batches : List (List ℕ),
          E.RunsWithin w (encodePoints P) batches
            (Ctime * (P.length * intRoot 1 P.length + 1))
            (Cspace * (P.length + 1)) ∧
          (decodeEnumeratedSets Q.card P batches).Nodup ∧
          (decodeEnumeratedSets Q.card P batches).toFinset =
            scaledCopiesIn (embedRatSet Q) (embedIntSet P.toFinset) := by
  classical
  obtain ⟨F⟩ := exists_pattern1D hQ
  set slen := F.offs.length with hslen_def
  have hs_eq_card : slen = Q.card := F.offs_length.trans F.xs_len_eq
  have hs_ge : 2 ≤ slen := by rw [hslen_def, F.offs_length]; exact F.xs_len_ge
  obtain ⟨r, C, E, hE⟩ := StreamingEnumerator.ofRealizesBounded
    (hl := by rw [pat1DCursor_width]; omega)
    (cursorEnc := WordEncoding.encode (α := Pat1DCursor))
    (doneOf := Pat1DCursor.done) (outBufOf := Pat1DCursor.outBuf)
    pat1DCursor_encode_zero pat1DCursor_encode_one
    (pat1DInitProg_realizesBounded F.offs)
    (pat1DStepProg_realizesBounded slen F.span)
  let Cw : ℕ := 5 * F.span + 5 * slen + 60
  let Ctime : ℕ := C * (50 * slen + 100)
  let Cspace : ℕ := 4 * slen + 10
  refine ⟨r, Cw, Ctime, Cspace, E, fun P w hnd hfit ↦ ?_⟩
  let n := P.length
  let words := encodePoints P
  let s := Memory.State.init words
  have hn_s : s.mem 1 = n := mem_init_encodePoints_len P
  have hb_eq : s.frontier = n + 2 := by simpa [Nat.mul_one] using frontier_init_encodePoints P
  have hlen_fit : Fits w (words.length + 1) := by
    rw [encodePoints_length]; exact hfit.of_le (by dsimp only [Cw]; nlinarith)
  have hin_fit : InputFits w words :=
    inputFits_encodePoints P (hfit.of_le (by dsimp only [Cw]; nlinarith))
      (hfit.of_le (by dsimp only [Cw]; nlinarith))
      (hfit.of_le (by dsimp only [Cw]; nlinarith))
  have hfit_alloc : Fits w (s.frontier + p1dAllocSz slen n + 40) :=
    hfit.of_le (by rw [hb_eq]; simp only [p1dAllocSz_size, Cw]; nlinarith)
  have hsafe_init : Pat1DInitSafe F.offs w () s := by
    refine ⟨by rw [hn_s, hb_eq]; omega, by rw [hn_s]; exact hfit_alloc,
      by rw [hn_s]; exact hfit.of_le (by dsimp only [Cw]; nlinarith),
      fun v hv ↦ ?_⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hv
    have hle := F.offs_le_span hm
    exact hfit.of_le (by dsimp only [Cw]; nlinarith)
  by_cases hn2 : n < 2
  · have hval : (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (pat1DInitProg F.offs ())) := by
      rw [pat1DInitProg_eq]
      refine validHistory_read_bind (by rw [hb_eq]; omega) ?_
      rw [hn_s]
      refine validHistory_alloc_bind
        (hfit_alloc.of_le (by simp only [p1dAllocSz_size]; nlinarith)) ?_
      simp only [hn2, ↓reduceIte]
      exact validHistory_write_bind (by simp only [p1dOut_addr, p1dAllocSz_size]; nlinarith)
        (fits_zero w) (validHistory_pure w _ _)
    have hres0 : (Memory.spec 0).clientResult s (pat1DInitProg F.offs ()) =
        ⟨1, p1dOut s.frontier slen n, s.frontier, n, 0⟩ := by
      rw [pat1DInitProg_eq]
      rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read, hn_s,
        StateTransitionSpec.clientResult_bind, clientState_alloc1D, clientResult_alloc1D]
      simp only [hn2, ↓reduceIte, hslen_def]
      rw [clientResult_bind_write, StateTransitionSpec.clientResult_pure]
    have hfr0 : ((Memory.spec 0).clientState s (pat1DInitProg F.offs ())).frontier =
        s.frontier + p1dAllocSz slen n := by
      rw [pat1DInitProg_eq]
      rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hn_s,
        StateTransitionSpec.clientState_bind, clientState_alloc1D, clientResult_alloc1D]
      simp only [hn2, ↓reduceIte, hslen_def]
      rw [clientState_bind_write, StateTransitionSpec.clientState_pure]
    have hc0 : memoryCost (pat1DInitProg F.offs ()) s ≤ 5 * slen + 15 := by
      rw [pat1DInitProg_eq]
      rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hn_s,
        memoryCost_bind', memoryCost_alloc, clientState_alloc1D, clientResult_alloc1D]
      simp only [hn2, ↓reduceIte]
      rw [memoryCost_bind', memoryCost_write, memoryCost_pure]
      simp only [p1dAllocSz_size]; nlinarith
    have hrun : MemoryBatchRun (pat1DStepProg slen F.span) Pat1DCursor.done Pat1DCursor.outBuf
        (Pat1DStepSafe slen F.span) (fun c _ ↦ 2 * slen * c.n) w
        ((Memory.spec 0).clientResult s (pat1DInitProg F.offs ()))
        ((Memory.spec 0).clientState s (pat1DInitProg F.offs ()))
        [] 0 (s.frontier + p1dAllocSz slen n) := by
      rw [← hfr0]; refine MemoryBatchRun.done ?_
      rw [hres0]; exact Nat.one_ne_zero
    have hRW := hE w words [] 0 (s.frontier + p1dAllocSz slen n) hlen_fit hin_fit hsafe_init
      hval hrun
    refine ⟨[], StreamingEnumerator.RunsWithin.mono hRW ?_ ?_,
      by simp [decodeEnumeratedSets_nil], ?_⟩
    · have hsum : memoryCost (pat1DInitProg F.offs ()) s + 0 + 1 + 0 + 1 ≤
          (50 * slen + 100) * (n * intRoot 1 n + 1) := by
        have : 1 ≤ n * intRoot 1 n + 1 := Nat.le_add_left 1 _
        nlinarith
      calc C * (memoryCost (pat1DInitProg F.offs ()) s + 0 + 1 + 0 + 1)
          ≤ C * ((50 * slen + 100) * (n * intRoot 1 n + 1)) := Nat.mul_le_mul_left C hsum
        _ = Ctime * (n * intRoot 1 n + 1) := by dsimp only [Ctime]; ring
    · rw [hfr0, max_self, hb_eq]; simp only [p1dAllocSz_size, Cspace]; nlinarith
    · rw [decodeEnumeratedSets_nil, List.toFinset_nil]
      ext S
      simp only [Finset.notMem_empty, false_iff, mem_scaledCopiesIn_iff]
      rintro ⟨hsub, c, t, hc, rfl⟩
      have hcard_S : ((embedRatSet Q).image (fun q ↦ c • q + t)).card = Q.card := by
        rw [Finset.card_image_of_injective _ (fun a b h ↦
          smul_right_injective (EuclideanSpace ℝ (Fin 1)) hc.ne' (add_right_cancel h)),
          card_embedRatSet]
      have hle_P : Q.card ≤ (embedIntSet P.toFinset).card := hcard_S ▸ Finset.card_le_card hsub
      have hP_le : (embedIntSet P.toFinset).card ≤ n := by
        rw [card_embedIntSet]; exact List.toFinset_card_le P
      omega
  · have hn : 2 ≤ n := by omega
    let b := s.frontier
    have hwf : Memory.WellFormed w s := Memory.wellFormed_init hin_fit hlen_fit
    let s1 : Memory.State := ⟨clear s.mem b (p1dAllocSz slen n), b + p1dAllocSz slen n⟩
    have hs1_wf : Memory.WellFormed w s1 := by
      refine ⟨hfit_alloc.of_le (by simp only [s1, p1dAllocSz_size]; nlinarith), fun a ↦ ?_⟩
      by_cases ho : (Block.mk b (p1dAllocSz slen n)).Owns a
      · simp only [s1, clear_of_owns ho]; exact fits_zero w
      · simp only [s1, clear_of_not_owns ho]; exact hwf.2 a
    have hin1 : ∀ p (hp : p < n), s1.mem (2 + p) = Signed.encode ((P[p]'hp) 0) := fun p hp ↦ by
      have hno : ¬ (Block.mk b (p1dAllocSz slen n)).Owns (2 + p) := by
        simp only [Block.Owns, b, hb_eq]; omega
      simp only [s1, clear_of_not_owns hno]
      have := mem_init_encodePoints_coord P hp (show 0 < 1 by omega)
      simpa [Nat.mul_one, Nat.add_zero] using this
    obtain ⟨hv_io, hm_io, hio_v, hc_io⟩ := initIotaProg_spec (w := w) (s := s1) ⟨p1dOrd b, n⟩
      (by dsimp only [s1]; rw [p1dOrd_addr]; simp only [p1dAllocSz_size]; nlinarith)
      (hfit_alloc.of_le (by simp only [p1dAllocSz_size]; nlinarith))
    dsimp only at hm_io hio_v hc_io
    obtain ⟨s2, hs2_def⟩ : ∃ st : Memory.State,
        st = (Memory.spec 0).clientState s1 (initIotaProg ⟨p1dOrd b, n⟩) := ⟨_, rfl⟩
    rw [← hs2_def] at hm_io hio_v
    have hs2_wf : Memory.WellFormed w s2 := by
      rw [hs2_def]; exact wellFormed_clientState _ hs1_wf hv_io
    have hmsv : MergeSortValid ⟨2, p1dOrd b, p1dTmp b n, n⟩ s2 :=
      ⟨by rw [hm_io.1]; simp only [s1, p1dAllocSz_size]; nlinarith,
       by rw [hm_io.1]; dsimp only [s1]; rw [p1dOrd_addr]; simp only [p1dAllocSz_size]; nlinarith,
       by rw [hm_io.1]; simp only [s1, p1dTmp_addr]; nlinarith,
       Or.inl (by rw [p1dOrd_addr, p1dTmp_addr]),
       fun k hk ↦ by
         dsimp only at hk ⊢; rw [hio_v k hk, hm_io.1]
         simp only [s1, p1dAllocSz_size]; nlinarith,
       fun k hk ↦ Or.inl (by
         dsimp only at hk ⊢; rw [hio_v k hk]; dsimp only [b, hb_eq]; rw [p1dOrd_addr]; omega),
       fun k hk ↦ Or.inl (by
         dsimp only at hk ⊢; rw [hio_v k hk]; simp only [p1dTmp_addr, b, hb_eq]; omega)⟩
    obtain ⟨hv_ms, hm_ms, hperm_ms, hsort_ms, hc_ms⟩ :=
      mergeSortProg_spec (w := w) ⟨2, p1dOrd b, p1dTmp b n, n⟩ hmsv hs2_wf
    dsimp only at hm_ms hperm_ms hsort_ms hc_ms
    obtain ⟨s3, hs3_def⟩ : ∃ st : Memory.State,
        st = (Memory.spec 0).clientState s2 (mergeSortProg ⟨2, p1dOrd b, p1dTmp b n, n⟩) := ⟨_, rfl⟩
    rw [← hs3_def] at hm_ms hperm_ms hsort_ms
    have hs3_wf : Memory.WellFormed w s3 := by
      rw [hs3_def]; exact wellFormed_clientState _ hs2_wf hv_ms
    have hs3_fr : s3.frontier = b + p1dAllocSz slen n := by rw [hm_ms.1, hm_io.1]
    obtain ⟨hv_wc, hm_wc, hwc_v, hc_wc⟩ := writeConstListProg_spec (w := w) F.offs (p1dOffs b n) s3
      (by rw [hs3_fr]; simp only [p1dOffs_addr, p1dAllocSz_size]; nlinarith)
      (fun v hv ↦ by
        obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hv
        exact hfit.of_le (by have := F.offs_le_span hm; dsimp only [Cw]; nlinarith))
    obtain ⟨s4, hs4_def⟩ : ∃ st : Memory.State,
        st = (Memory.spec 0).clientState s3 (writeConstListProg F.offs (p1dOffs b n)) := ⟨_, rfl⟩
    rw [← hs4_def] at hm_wc hwc_v
    have hs4_wf : Memory.WellFormed w s4 := by
      rw [hs4_def]; exact wellFormed_clientState _ hs3_wf hv_wc
    have hs4_fr : s4.frontier = b + p1dAllocSz slen n := hm_wc.1.trans hs3_fr
    obtain ⟨s5, hs5_def⟩ : ∃ st : Memory.State,
        st = ⟨Function.update s4.mem (p1dOut b slen n) 0, s4.frontier⟩ := ⟨_, rfl⟩
    have hs5_fr : s5.frontier = b + p1dAllocSz slen n := by rw [hs5_def]; exact hs4_fr
    have hs5_wf : Memory.WellFormed w s5 := by
      rw [hs5_def]
      refine ⟨hs4_wf.1, fun a ↦ ?_⟩
      by_cases ha : a = p1dOut b slen n
      · subst ha; simp only [Function.update_self]; exact fits_zero w
      · simp only [Function.update_of_ne ha]; exact hs4_wf.2 a
    have hst_init : (Memory.spec 0).clientState s (pat1DInitProg F.offs ()) = s5 := by
      rw [pat1DInitProg_eq]
      rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hn_s,
        StateTransitionSpec.clientState_bind, clientState_alloc1D, clientResult_alloc1D]
      simp only [hn2, ↓reduceIte]
      rw [StateTransitionSpec.clientState_bind, ← hs2_def, StateTransitionSpec.clientState_bind,
        ← hs3_def, StateTransitionSpec.clientState_bind, ← hs4_def, clientState_bind_write,
        StateTransitionSpec.clientState_pure, ← hs5_def]
    have hres_init : (Memory.spec 0).clientResult s (pat1DInitProg F.offs ()) =
        ⟨0, p1dOut b slen n, b, n, 0⟩ := by
      rw [pat1DInitProg_eq]
      rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read, hn_s,
        StateTransitionSpec.clientResult_bind, clientState_alloc1D, clientResult_alloc1D]
      simp only [hn2, ↓reduceIte]
      rw [StateTransitionSpec.clientResult_bind, ← hs2_def, StateTransitionSpec.clientResult_bind,
        ← hs3_def, StateTransitionSpec.clientResult_bind, ← hs4_def, clientResult_bind_write,
        StateTransitionSpec.clientResult_pure]
    have hval_init : (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (pat1DInitProg F.offs ())) := by
      rw [pat1DInitProg_eq]
      refine validHistory_read_bind (by rw [hb_eq]; omega) ?_
      rw [hn_s]
      refine validHistory_alloc_bind
        (hfit_alloc.of_le (by simp only [p1dAllocSz_size]; nlinarith)) ?_
      simp only [hn2, ↓reduceIte]
      refine validHistory_bind_step hv_io ?_; rw [clientState_width, ← hs2_def]
      refine validHistory_bind_step hv_ms ?_; rw [clientState_width, ← hs3_def]
      refine validHistory_bind_step hv_wc ?_; rw [clientState_width, ← hs4_def]
      exact validHistory_write_bind
        (by rw [hs4_fr]; simp only [p1dOut_addr, p1dAllocSz_size]; nlinarith)
        (fits_zero w) (validHistory_pure w _ _)
    have hs5_ord : ∀ u < n, s5.mem (p1dOrd b + u) = s3.mem (p1dOrd b + u) := fun u hu ↦ by
      rw [hs5_def]
      simp only [Function.update_of_ne (by rw [p1dOrd_addr]; simp only [p1dOut_addr]; omega :
        p1dOrd b + u ≠ p1dOut b slen n)]
      exact hm_wc.2 _ (Or.inl (by rw [p1dOrd_addr]; simp only [p1dOffs_addr]; omega))
    have hs5_in : ∀ p (hp : p < n), s5.mem (2 + p) = Signed.encode ((P[p]'hp) 0) := fun p hp ↦ by
      rw [hs5_def]
      simp only [Function.update_of_ne (by simp only [p1dOut_addr, b, hb_eq]; omega :
        2 + p ≠ p1dOut b slen n)]
      rw [hm_wc.2 _ (Or.inl (by simp only [p1dOffs_addr, b, hb_eq]; omega)),
        hm_ms.2 _ (Or.inl (by dsimp only [b, hb_eq]; rw [p1dOrd_addr]; omega))
          (Or.inl (by simp only [p1dTmp_addr, b, hb_eq]; omega)),
        hm_io.2 _ (Or.inl (by dsimp only [b, hb_eq]; rw [p1dOrd_addr]; omega))]
      exact hin1 p hp
    have hs5_off : ∀ m (hm : m < slen), s5.mem (p1dOffs b n + m) = F.offs[m]'(hslen_def ▸ hm) :=
      fun m hm ↦ by
        rw [hs5_def]
        simp only [Function.update_of_ne (by simp only [p1dOffs_addr]; omega :
          p1dOffs b n + m ≠ p1dOut b slen n)]
        exact hwc_v m (hslen_def ▸ hm)
    have hs2_in : ∀ p (hp : p < n), s2.mem (2 + p) = Signed.encode ((P[p]'hp) 0) := fun p hp ↦ by
      rw [hm_io.2 _ (Or.inl (by dsimp only [b, hb_eq]; rw [p1dOrd_addr]; omega))]
      exact hin1 p hp
    have hslice_s2 : memSlice s2.mem (p1dOrd b) 0 n = List.range n := by
      apply List.ext_getElem (by rw [memSlice_length, List.length_range]; omega)
      intro u hu1 _
      rw [memSlice_getElem s2.mem (p1dOrd b) 0 n u (by rw [memSlice_length] at hu1; omega),
        List.getElem_range, Nat.zero_add]
      exact hio_v u (by rw [memSlice_length] at hu1; omega)
    have hperm_range : List.Perm (memSlice s3.mem (p1dOrd b) 0 n) (List.range n) :=
      hslice_s2 ▸ hperm_ms
    have hord_lt : ∀ u < n, s5.mem (p1dOrd b + u) < n := fun u hu ↦ by
      rw [hs5_ord u hu]
      have hmem : s3.mem (p1dOrd b + u) ∈ memSlice s3.mem (p1dOrd b) 0 n := by
        rw [List.mem_iff_getElem]
        exact ⟨u, by rw [memSlice_length]; omega, by
          rw [memSlice_getElem s3.mem (p1dOrd b) 0 n u (by omega), Nat.zero_add]⟩
      exact List.mem_range.mp (hperm_range.subset hmem)
    have hord_nd : (memSlice s3.mem (p1dOrd b) 0 n).Nodup :=
      hperm_range.nodup_iff.mpr List.nodup_range
    have hord_inj : ∀ u < n, ∀ v < n, s5.mem (p1dOrd b + u) = s5.mem (p1dOrd b + v) → u = v := by
      intro u hu v hv heq
      rw [hs5_ord u hu, hs5_ord v hv] at heq
      have hget : (memSlice s3.mem (p1dOrd b) 0 n)[u]'(by rw [memSlice_length]; omega) =
          (memSlice s3.mem (p1dOrd b) 0 n)[v]'(by rw [memSlice_length]; omega) := by
        rw [memSlice_getElem s3.mem (p1dOrd b) 0 n u (by omega),
          memSlice_getElem s3.mem (p1dOrd b) 0 n v (by omega), Nat.zero_add, Nat.zero_add, heq]
      exact (List.Nodup.getElem_inj_iff hord_nd).mp hget
    have hord_surj : ∀ p < n, ∃ u < n, s5.mem (p1dOrd b + u) = p := fun p hp ↦ by
      have hmem : p ∈ memSlice s3.mem (p1dOrd b) 0 n :=
        hperm_range.symm.subset (List.mem_range.mpr hp)
      obtain ⟨u, hu, heq⟩ := List.mem_iff_getElem.mp hmem
      rw [memSlice_length] at hu
      rw [memSlice_getElem s3.mem (p1dOrd b) 0 n u hu, Nat.zero_add] at heq
      exact ⟨u, by omega, by rw [hs5_ord u (by omega)]; exact heq⟩
    have hord_mono : ∀ p q (hpq : p < q) (hq : q < n),
        (P[s5.mem (p1dOrd b + p)]'(hord_lt p (lt_trans hpq hq))) 0 <
          (P[s5.mem (p1dOrd b + q)]'(hord_lt q hq)) 0 := by
      intro p q hpq hq
      have hle_s := hsort_ms p q hpq hq
      rw [← hs5_ord p (lt_trans hpq hq), ← hs5_ord q hq,
        hs2_in _ (hord_lt p (lt_trans hpq hq)), hs2_in _ (hord_lt q hq),
        signedLe_encode_iff] at hle_s
      have hne : (P[s5.mem (p1dOrd b + p)]'(hord_lt p (lt_trans hpq hq))) 0 ≠
          (P[s5.mem (p1dOrd b + q)]'(hord_lt q hq)) 0 := by
        intro h0
        have hpt : P[s5.mem (p1dOrd b + p)]'(hord_lt p (lt_trans hpq hq)) =
            P[s5.mem (p1dOrd b + q)]'(hord_lt q hq) := by
          funext ax; fin_cases ax; exact h0
        have hidx := (List.Nodup.getElem_inj_iff hnd).mp hpt
        have := hord_inj p (lt_trans hpq hq) q hq hidx
        omega
      exact lt_of_le_of_ne hle_s hne
    have hcw_b1 : 4 * maxCoordMag P + 5 ≤ Cw * (P.length + maxCoordMag P + 1) := by
      have h1 : 5 ≤ Cw := by dsimp only [Cw]; omega
      have h2 := Nat.mul_le_mul_right (P.length + maxCoordMag P + 1) h1
      omega
    have hcw_b2 : F.span * (4 * maxCoordMag P + 5) + 2 ≤ Cw * (P.length + maxCoordMag P + 1) := by
      have h1 : 5 * F.span + 2 ≤ Cw := by dsimp only [Cw]; omega
      have h2 := Nat.mul_le_mul_right (P.length + maxCoordMag P + 1) h1
      have h3 : (5 * F.span + 2) * (P.length + maxCoordMag P + 1) =
          F.span * (5 * P.length + 5 * maxCoordMag P + 5) +
            2 * (P.length + maxCoordMag P + 1) := by ring
      have h4 : F.span * (4 * maxCoordMag P + 5) ≤
          F.span * (5 * P.length + 5 * maxCoordMag P + 5) :=
        Nat.mul_le_mul_left F.span (by omega)
      omega
    have hxF : ∀ p < n, ∀ q < n,
        Fits w (s5.mem (2 + p) + s5.mem (2 + q) + 3) ∧
        Fits w (F.span * (s5.mem (2 + p) + s5.mem (2 + q) + 3) + 2) := fun p hp q hq ↦ by
      rw [hs5_in p hp, hs5_in q hq]
      have hmp := natAbs_coord_le_maxCoordMag (List.getElem_mem hp) (0 : Fin 1)
      have hmq := natAbs_coord_le_maxCoordMag (List.getElem_mem hq) (0 : Fin 1)
      have hsum : Signed.encode ((P[p]'hp) 0) + Signed.encode ((P[q]'hq) 0) + 3 ≤
          4 * maxCoordMag P + 5 := by
        unfold Signed.encode; split_ifs <;> omega
      have hmul := Nat.mul_le_mul_left F.span hsum
      exact ⟨hfit.of_le (by omega), hfit.of_le (by omega)⟩
    have h2sn_fit : Fits w (2 * F.offs.length * P.length + 2) := by
      apply hfit.of_le
      have h1 : 2 * F.offs.length + 2 ≤ Cw := by dsimp only [Cw]; omega
      have h2 := Nat.mul_le_mul_right (P.length + maxCoordMag P + 1) h1
      have h3 : (2 * F.offs.length + 2) * (P.length + maxCoordMag P + 1) =
          2 * F.offs.length * P.length + 2 * F.offs.length * maxCoordMag P +
          2 * F.offs.length + 2 * P.length + 2 * maxCoordMag P + 2 := by ring
      omega
    obtain ⟨batches, loopCost, hrun, hloop_c, hdec⟩ :=
      pat1D_run_batches F hn (by rw [hb_eq]; omega) hfit_alloc h2sn_fit
        (n - 1) 0 s5 (by omega) hs5_fr hs5_wf hord_lt hord_mono hs5_in hs5_off hxF
    have hrun' : MemoryBatchRun (pat1DStepProg slen F.span) Pat1DCursor.done Pat1DCursor.outBuf
        (Pat1DStepSafe slen F.span) (fun c _ ↦ 2 * slen * c.n) w
        ((Memory.spec 0).clientResult s (pat1DInitProg F.offs ()))
        ((Memory.spec 0).clientState s (pat1DInitProg F.offs ()))
        batches loopCost (b + p1dAllocSz slen n) := by
      rw [hres_init, hst_init]; exact hrun
    have hRW := hE w words batches loopCost (b + p1dAllocSz slen n) hlen_fit hin_fit hsafe_init
      hval_init hrun'
    have hinit_c : memoryCost (pat1DInitProg F.offs ()) s ≤ 16 * (n * n) + 12 * slen * n + 40 := by
      rw [pat1DInitProg_eq]
      rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hn_s,
        memoryCost_bind', memoryCost_alloc, clientState_alloc1D, clientResult_alloc1D]
      simp only [hn2, ↓reduceIte]
      rw [memoryCost_bind', ← hs2_def, memoryCost_bind', ← hs3_def, memoryCost_bind', ← hs4_def,
        memoryCost_bind', memoryCost_write, memoryCost_pure]
      have hlog : Nat.log 2 (n + 1) ≤ n + 1 := by
        simpa [intRoot_one] using natLog_le_mul_intRoot_succ (d := 1) (n := n) le_rfl
      have hsn_ge : slen ≤ slen * n := Nat.le_mul_of_pos_right slen (by omega)
      have halloc_eq : p1dAllocSz slen n = slen * n + 2 * n + 3 * slen + 4 := by
        simp only [p1dAllocSz_size]; ring
      have hms_clean : (Nat.log 2 (n + 1) + 1) * (8 * n + 1) ≤ 16 * (n * n) + 2 * slen * n := by
        have h1 : Nat.log 2 (n + 1) + 1 ≤ n + 2 := by omega
        have h2 := Nat.mul_le_mul_right (8 * n + 1) h1
        have h3 : (n + 2) * (8 * n + 1) = 8 * (n * n) + 17 * n + 2 := by ring
        have h4 : 16 * n ≤ 8 * (n * n) := by
          have := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right n hn); omega
        have h5 : 2 * n ≤ slen * n := Nat.mul_le_mul_right n hs_ge
        have h6 : 2 * slen * n = 2 * (slen * n) := by ring
        omega
      have hio_c : memoryCost (initIotaProg ⟨p1dOrd b, n⟩) s1 ≤ n := hc_io
      have hwc_c : memoryCost (writeConstListProg F.offs (p1dOffs b n)) s3 ≤ slen := hc_wc
      have hms_c : memoryCost (mergeSortProg ⟨2, p1dOrd b, p1dTmp b n, n⟩) s2 ≤
          (Nat.log 2 (n + 1) + 1) * (8 * n + 1) := hc_ms
      have h3n : 3 * n ≤ 2 * (slen * n) := by
        have := Nat.mul_le_mul_right n hs_ge; omega
      have h2sn2 : 2 * slen * n = 2 * (slen * n) := by ring
      have h12sn : 12 * slen * n = 12 * (slen * n) := by ring
      change 1 + (p1dAllocSz slen n + 1 + (memoryCost (initIotaProg ⟨p1dOrd b, n⟩) s1 +
        (memoryCost (mergeSortProg ⟨2, p1dOrd b, p1dTmp b n, n⟩) s2 +
         (memoryCost (writeConstListProg F.offs (p1dOffs b n)) s3 + (1 + 0))))) ≤ _
      omega
    have hpeak : max ((Memory.spec 0).clientState s (pat1DInitProg F.offs ())).frontier
        (b + p1dAllocSz slen n) ≤ Cspace * (n + 1) := by
      rw [hst_init, hs5_fr, max_self]; dsimp only [b]; rw [hb_eq]
      have halloc_eq : p1dAllocSz slen n = slen * n + 2 * n + 3 * slen + 4 := by
        simp only [p1dAllocSz_size]; ring
      have hc_eq : Cspace * (n + 1) = 4 * slen * n + 4 * slen + 10 * n + 10 := by
        dsimp only [Cspace]; ring
      have h4sn : 4 * slen * n = 4 * (slen * n) := by ring
      omega
    obtain ⟨hflat_nd, hflat_eq⟩ :=
      pat1D_flat_nodup_and_eq F hnd hord_lt hord_inj hord_surj hord_mono
    have hdec' : decodeEnumeratedSets slen P batches =
        ((List.range n).map (fun d ↦ 0 + d)).flatMap (fun i' ↦
          ((List.range (n - (i' + 1))).map (fun d ↦ i' + 1 + d)).flatMap
            (decoded1DRow F P (fun u ↦ s5.mem (p1dOrd b + u)) i')) := by
      simpa only [show n - 1 + 1 = n by omega] using hdec
    refine ⟨batches, StreamingEnumerator.RunsWithin.mono hRW ?_ hpeak,
      by rw [← hs_eq_card, hdec']; exact hflat_nd, by rw [← hs_eq_card, hdec']; exact hflat_eq⟩
    have hloop_c' : loopCost ≤ n * (24 * slen * n + 2 * slen + 10) := by
      simpa only [show n - 1 + 1 = n by omega] using hloop_c
    have hsum : memoryCost (pat1DInitProg F.offs ()) s + 0 + 1 + loopCost + 1 ≤
        (50 * slen + 100) * (n * intRoot 1 n + 1) := by
      rw [intRoot_one]
      have h1 : n * (24 * slen * n + 2 * slen + 10) =
          24 * slen * (n * n) + 2 * slen * n + 10 * n := by ring
      have h2 : n ≤ n * n := Nat.le_mul_of_pos_right n (by omega)
      have h3 : slen * n ≤ slen * (n * n) := Nat.mul_le_mul_left slen h2
      have h4 : (50 * slen + 100) * (n * n + 1) =
          50 * (slen * (n * n)) + 50 * slen + 100 * (n * n) + 100 := by ring
      have h5 : 24 * slen * (n * n) = 24 * (slen * (n * n)) := by ring
      have h6 : 12 * slen * n = 12 * (slen * n) := by ring
      have h7 : 2 * slen * n = 2 * (slen * n) := by ring
      omega
    calc C * (memoryCost (pat1DInitProg F.offs ()) s + 0 + 1 + loopCost + 1)
        ≤ C * ((50 * slen + 100) * (n * intRoot 1 n + 1)) := Nat.mul_le_mul_left C hsum
      _ = Ctime * (n * intRoot 1 n + 1) := by dsimp only [Ctime]; ring

end Papers.arxiv_2112_14980
