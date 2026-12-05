module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Bridged Hamiltonian
   Cycles in Sub-critical Random Geometric Graphs", arXiv:2112.05641,
   https://arxiv.org/abs/2112.05641. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_05641.BoxCrossingDuality

import Mathlib.Tactic.FinCases

/-!
# Dense Backbone Uniqueness and Component Isolation

This module applies the planar box crossing duality of `BoxCrossingDuality` to establish
uniqueness of the dense `8`-connected backbone component under `HasBackboneCrossings` and spatial
isolation of every non-backbone dense component (`backbone_component_unique_and_isolated`),
corresponding to Section 3 and Section 4 ("Isolated dense components") of Ganesan
(`arXiv:2112.05641`).
-/

public section

namespace Papers.arxiv_2112_05641

open Combinatorics.Grid SimpleGraph

section BackboneUniquenessAndIsolation

private lemma vec2_zero (a b : ℤ) : (![a, b] : Fin 2 → ℤ) 0 = a := rfl
private lemma vec2_one (a b : ℤ) : (![a, b] : Fin 2 → ℤ) 1 = b := rfl
private lemma fin2_cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

private lemma vec2_eq_iff {u v : Fin 2 → ℤ} : u = v ↔ u 0 = v 0 ∧ u 1 = v 1 :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩,
    fun ⟨h0, h1⟩ ↦ by ext i; match i with | 0 => exact h0 | 1 => exact h1⟩

private lemma bypass_list_properties {V : Type*} {G : SimpleGraph V}
    {u v : V} (w : G.Walk u v) {Q : V → Prop} (hw : ∀ z ∈ w.support, Q z) :
    ∃ (l : List V) (hne : l ≠ []), l.Nodup ∧ (∀ z ∈ l, Q z) ∧
      l.IsChain G.Adj ∧ l.head hne = u ∧ l.getLast hne = v := by
  classical
  exact ⟨w.bypass.support, w.bypass.support_ne_nil, w.bypass_isPath.support_nodup,
    fun z hz ↦ hw z (w.support_bypass_subset_support hz), w.bypass.isChain_adj_support,
    w.bypass.head_support, w.bypass.getLast_support⟩

/-- Predicate that lattice coordinate `v` corresponds to a `dense` cell in `Fin N × Fin N`. -/
def denseAt (N : ℕ) (dense : Fin N × Fin N → Bool) (v : Fin 2 → ℤ) : Prop :=
  ∃ ij : Fin N × Fin N, gridCoord N ij = v ∧ dense ij = true

theorem denseAt_def (N : ℕ) (dense : Fin N × Fin N → Bool) (v : Fin 2 → ℤ) :
    denseAt N dense v = (∃ ij : Fin N × Fin N, gridCoord N ij = v ∧ dense ij = true) := by rfl

@[simp]
theorem denseAt_gridCoord_iff {N : ℕ} {dense : Fin N × Fin N → Bool} {ij : Fin N × Fin N} :
    denseAt N dense (gridCoord N ij) ↔ dense ij = true :=
  ⟨fun ⟨_ij', hEq, hd⟩ ↦ (gridCoord_injective N hEq) ▸ hd, fun hd ↦ ⟨ij, rfl, hd⟩⟩

/-- Boolean density indicator on the shifted horizontal strip `[0, N) × [rM, (r + 1)M)`. -/
def horizStripDense {N M K : ℕ} (hN : N = K * M) (dense : Fin N × Fin N → Bool)
    (r : Fin K) (w : Fin 2 → ℤ) : Bool :=
  if hw : 0 ≤ w 0 ∧ w 0 < (N : ℤ) ∧ 0 ≤ w 1 ∧ w 1 < (M : ℤ) then
    dense (⟨w 0 |>.toNat, by omega⟩,
      ⟨(w 1 + ((r.1 * M : ℕ) : ℤ)).toNat, by
        have hm : r.1 * M + M ≤ K * M := by
          simpa [Nat.succ_mul] using Nat.mul_le_mul_right M r.isLt
        omega⟩)
  else false

/-- Boolean density indicator on the shifted vertical strip `[cM, (c + 1)M) × [0, N)`. -/
def vertStripDense {N M K : ℕ} (hN : N = K * M) (dense : Fin N × Fin N → Bool)
    (c : Fin K) (w : Fin 2 → ℤ) : Bool :=
  if hw : 0 ≤ w 0 ∧ w 0 < (M : ℤ) ∧ 0 ≤ w 1 ∧ w 1 < (N : ℤ) then
    dense (⟨(w 0 + ((c.1 * M : ℕ) : ℤ)).toNat, by
        have hm : c.1 * M + M ≤ K * M := by
          simpa [Nat.succ_mul] using Nat.mul_le_mul_right M c.isLt
        omega⟩,
      ⟨w 1 |>.toNat, by omega⟩)
  else false

theorem horizStripDense_eq_true_iff {N M K : ℕ} (hN : N = K * M)
    (dense : Fin N × Fin N → Bool) (r : Fin K) {w : Fin 2 → ℤ} (hw : w ∈ inBox N M) :
    horizStripDense hN dense r w = true ↔
      denseAt N dense (w + ![0, ((r.1 * M : ℕ) : ℤ)]) := by
  rw [mem_inBox_iff] at hw; dsimp only [horizStripDense]; split_ifs with h
  · refine ⟨fun hd ↦ ⟨_, ?_, hd⟩, fun ⟨ij, hEq, hd⟩ ↦ ?_⟩
    · rw [vec2_eq_iff]; simp only [gridCoord_apply_zero, gridCoord_apply_one,
        Pi.add_apply, vec2_zero, vec2_one, add_zero]
      constructor <;> omega
    · have h0 := congr_fun hEq 0; have h1 := congr_fun hEq 1
      simp only [gridCoord_apply_zero, gridCoord_apply_one, Pi.add_apply,
        vec2_zero, vec2_one, add_zero] at h0 h1
      have hij : ij = (⟨w 0 |>.toNat, by omega⟩, ⟨(w 1 + ((r.1 * M : ℕ) : ℤ)).toNat, by
          have hm : r.1 * M + M ≤ K * M := by
            simpa [Nat.succ_mul] using Nat.mul_le_mul_right M r.isLt
          omega⟩) := Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
      exact hij ▸ hd
  · exact absurd hw h

theorem vertStripDense_eq_true_iff {N M K : ℕ} (hN : N = K * M)
    (dense : Fin N × Fin N → Bool) (c : Fin K) {w : Fin 2 → ℤ} (hw : w ∈ inBox M N) :
    vertStripDense hN dense c w = true ↔
      denseAt N dense (w + ![((c.1 * M : ℕ) : ℤ), 0]) := by
  rw [mem_inBox_iff] at hw; dsimp only [vertStripDense]; split_ifs with h
  · refine ⟨fun hd ↦ ⟨_, ?_, hd⟩, fun ⟨ij, hEq, hd⟩ ↦ ?_⟩
    · rw [vec2_eq_iff]; simp only [gridCoord_apply_zero, gridCoord_apply_one,
        Pi.add_apply, vec2_zero, vec2_one, add_zero]
      constructor <;> omega
    · have h0 := congr_fun hEq 0; have h1 := congr_fun hEq 1
      simp only [gridCoord_apply_zero, gridCoord_apply_one, Pi.add_apply,
        vec2_zero, vec2_one, add_zero] at h0 h1
      have hij : ij = (⟨(w 0 + ((c.1 * M : ℕ) : ℤ)).toNat, by
          have hm : c.1 * M + M ≤ K * M := by
            simpa [Nat.succ_mul] using Nat.mul_le_mul_right M c.isLt
          omega⟩, ⟨w 1 |>.toNat, by omega⟩) :=
        Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
      exact hij ▸ hd
  · exact absurd hw h

/-- The backbone crossing event `F_n`: each horizontal `N × M` strip `[0, N) × [rM, (r + 1)M)`
has an `8`-connected left-to-right dense crossing, and each vertical `M × N` strip
`[cM, (c + 1)M) × [0, N)` has an `8`-connected top-to-bottom dense crossing. -/
def HasBackboneCrossings (N M K : ℕ) (hN : N = K * M) (dense : Fin N × Fin N → Bool) : Prop :=
  (∀ r : Fin K, ∃ p, IsBoxMooreLRCrossing N M
    (fun w ↦ horizStripDense hN dense r w = true) p) ∧
  (∀ c : Fin K, ∃ q, IsBoxMooreTBCrossing M N
    (fun w ↦ vertStripDense hN dense c w = true) q)

theorem hasBackboneCrossings_def (N M K : ℕ) (hN : N = K * M) (dense : Fin N × Fin N → Bool) :
    HasBackboneCrossings N M K hN dense =
      ((∀ r : Fin K, ∃ p, IsBoxMooreLRCrossing N M
        (fun w ↦ horizStripDense hN dense r w = true) p) ∧
      (∀ c : Fin K, ∃ q, IsBoxMooreTBCrossing M N
        (fun w ↦ vertStripDense hN dense c w = true) q)) := by rfl

theorem hasBackboneCrossings_iff (N M K : ℕ) (hN : N = K * M) (dense : Fin N × Fin N → Bool) :
    HasBackboneCrossings N M K hN dense ↔
      (∀ r : Fin K, ∃ p, IsBoxMooreLRCrossing N M
        (fun w ↦ horizStripDense hN dense r w = true) p) ∧
      (∀ c : Fin K, ∃ q, IsBoxMooreTBCrossing M N
        (fun w ↦ vertStripDense hN dense c w = true) q) := by rfl

/-- The maximal `8`-connected dense component `T(A)` containing cell `A`
(`∅` if `dense A = false`). -/
def denseComp (N : ℕ) (dense : Fin N × Fin N → Bool) (A : Fin N × Fin N) :
    Set (Fin N × Fin N) :=
  if hA : dense A = true then
    {z : Fin N × Fin N | ∃ hz : dense z = true,
      ((cellMooreGraph N).induce {u : Fin N × Fin N | dense u = true}).Reachable ⟨A, hA⟩ ⟨z, hz⟩}
  else ∅

theorem denseComp_def (N : ℕ) (dense : Fin N × Fin N → Bool) (A : Fin N × Fin N) :
    denseComp N dense A =
      if hA : dense A = true then
        {z : Fin N × Fin N | ∃ hz : dense z = true,
          ((cellMooreGraph N).induce {u : Fin N × Fin N | dense u = true}).Reachable
            ⟨A, hA⟩ ⟨z, hz⟩}
      else ∅ := by rfl

@[simp]
theorem mem_denseComp_iff {N : ℕ} {dense : Fin N × Fin N → Bool} {A z : Fin N × Fin N} :
    z ∈ denseComp N dense A ↔ ∃ (hA : dense A = true) (hz : dense z = true),
      ((cellMooreGraph N).induce {u : Fin N × Fin N | dense u = true}).Reachable
        ⟨A, hA⟩ ⟨z, hz⟩ := by
  by_cases hA : dense A = true <;> simp [denseComp_def, hA]

theorem denseComp_eq_empty_of_false {N : ℕ} {dense : Fin N × Fin N → Bool}
    {A : Fin N × Fin N} (hA : dense A = false) :
    denseComp N dense A = ∅ := by
  ext z; simp [mem_denseComp_iff, hA]

theorem self_mem_denseComp {N : ℕ} {dense : Fin N × Fin N → Bool}
    {A : Fin N × Fin N} (hA : dense A = true) :
    A ∈ denseComp N dense A :=
  mem_denseComp_iff.mpr ⟨hA, hA, Reachable.rfl⟩

theorem dense_of_mem_denseComp {N : ℕ} {dense : Fin N × Fin N → Bool}
    {A z : Fin N × Fin N} (hz : z ∈ denseComp N dense A) :
    dense z = true :=
  (mem_denseComp_iff.mp hz).2.1

theorem denseComp_eq_of_mem {N : ℕ} {dense : Fin N × Fin N → Bool}
    {A z : Fin N × Fin N} (hz : z ∈ denseComp N dense A) :
    denseComp N dense z = denseComp N dense A := by
  obtain ⟨hA, hz_d, hreach⟩ := mem_denseComp_iff.mp hz
  ext w; simp only [mem_denseComp_iff]
  exact ⟨fun ⟨_, hw, hr⟩ ↦ ⟨hA, hw, hreach.trans hr⟩,
    fun ⟨_, hw, hr⟩ ↦ ⟨hz_d, hw, hreach.symm.trans hr⟩⟩

theorem denseComp_eq_of_adj {N : ℕ} {dense : Fin N × Fin N → Bool}
    {u v : Fin N × Fin N} (hu : dense u = true) (hv : dense v = true)
    (hadj : intLInfDist (gridCoord N u) (gridCoord N v) ≤ 1) :
    denseComp N dense u = denseComp N dense v := by
  by_cases huv : u = v
  · subst huv; rfl
  · have hdist : intLInfDist (gridCoord N u) (gridCoord N v) = 1 :=
      Nat.le_antisymm hadj (Nat.pos_of_ne_zero fun h0 ↦
        huv (gridCoord_injective N (intLInfDist_eq_zero_iff.mp h0)))
    have hadj_g : ((cellMooreGraph N).induce {x | dense x = true}).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
      simpa [cellMooreGraph_adj] using hdist
    exact denseComp_eq_of_mem (mem_denseComp_iff.mpr ⟨hv, hu, hadj_g.symm.reachable⟩)

theorem gridCoord_image_denseComp_subset_inBox {N : ℕ} (dense : Fin N × Fin N → Bool)
    (A : Fin N × Fin N) :
    gridCoord N '' denseComp N dense A ⊆ inBox N N := by
  rintro _ ⟨z, _, rfl⟩; exact gridCoord_mem_inBox N z

theorem gridCoord_image_denseComp_starPreconnected {N : ℕ} (dense : Fin N × Fin N → Bool)
    (A : Fin N × Fin N) :
    ((intStarGraph 2).induce (gridCoord N '' denseComp N dense A)).Preconnected := by
  rintro ⟨_, ⟨u, hu, rfl⟩⟩ ⟨_, ⟨v, hv, rfl⟩⟩
  obtain ⟨hA, _, hru⟩ := mem_denseComp_iff.mp hu
  obtain ⟨_, _, hrv⟩ := mem_denseComp_iff.mp hv
  obtain ⟨w⟩ := hru.symm.trans hrv
  have hw_lift : ∀ {a b : {u : Fin N × Fin N | dense u = true}}
      (q : ((cellMooreGraph N).induce {u | dense u = true}).Walk a b)
      (ha : a.1 ∈ denseComp N dense A),
      ((intStarGraph 2).induce (gridCoord N '' denseComp N dense A)).Reachable
        ⟨gridCoord N a.1, ⟨a.1, ha, rfl⟩⟩
        ⟨gridCoord N b.1, ⟨b.1, by
          obtain ⟨_, _, hra⟩ := mem_denseComp_iff.mp ha
          exact mem_denseComp_iff.mpr ⟨hA, b.2, hra.trans q.reachable⟩, rfl⟩⟩ := by
    intro a b q; induction q with
    | nil => intro _; exact Reachable.rfl
    | @cons a c b hadj _ ih =>
      intro ha; obtain ⟨_, _, hra⟩ := mem_denseComp_iff.mp ha
      have hc : c.1 ∈ denseComp N dense A :=
        mem_denseComp_iff.mpr ⟨hA, c.2, hra.trans hadj.reachable⟩
      have hadj' : ((intStarGraph 2).induce (gridCoord N '' denseComp N dense A)).Adj
          ⟨gridCoord N a.1, ⟨a.1, ha, rfl⟩⟩ ⟨gridCoord N c.1, ⟨c.1, hc, rfl⟩⟩ := by
        change (intStarGraph 2).Adj (gridCoord N a.1) (gridCoord N c.1)
        rw [intStarGraph_adj_iff]; exact cellMooreGraph_adj.mp hadj
      exact hadj'.reachable.trans (ih hc)
  exact hw_lift w hu

private lemma denseComp_const_along_mooreList {N : ℕ} {dense : Fin N × Fin N → Bool}
    (l : List (Fin 2 → ℤ)) (hl : l ≠ [])
    (hc : l.IsChain (mooreLatticeGraph 2).Adj) (hd : ∀ v ∈ l, denseAt N dense v) :
    ∀ {u v : Fin 2 → ℤ}, u ∈ l → v ∈ l →
      ∀ {iu iv : Fin N × Fin N}, gridCoord N iu = u → gridCoord N iv = v →
      denseComp N dense iu = denseComp N dense iv := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    intro u v hu hv iu iv hiu hiv
    have hhead : ∀ w ∈ a :: t, ∀ {iw ia : Fin N × Fin N},
        gridCoord N iw = w → gridCoord N ia = a → denseComp N dense iw = denseComp N dense ia := by
      clear u v hu hv iu iv hiu hiv; cases t with
      | nil =>
        intro w hw iw ia hiw hia; rw [List.mem_singleton.mp hw] at hiw
        exact congrArg (denseComp N dense) (gridCoord_injective N (hiw.trans hia.symm))
      | cons b t' =>
        intro w hw iw ia hiw hia
        obtain ⟨ib, hib_eq, hib_d⟩ := hd b (List.mem_cons_of_mem a List.mem_cons_self)
        have hia_d : dense ia = true := by
          obtain ⟨ia', hia'_eq, hia'_d⟩ := hd a List.mem_cons_self
          exact (gridCoord_injective N (hia.trans hia'_eq.symm)) ▸ hia'_d
        have hab : denseComp N dense ib = denseComp N dense ia := by
          refine denseComp_eq_of_adj hib_d hia_d ?_
          rw [hib_eq, hia]
          exact (mooreLatticeGraph_adj.mp (List.isChain_cons_cons.mp hc).1.symm).le
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact congrArg (denseComp N dense) (gridCoord_injective N (hiw.trans hia.symm))
        · exact (ih (List.cons_ne_nil b t') (List.isChain_cons_cons.mp hc).2
            (fun z hz ↦ hd z (List.mem_cons_of_mem a hz)) hw' List.mem_cons_self
            hiw hib_eq).trans hab
    obtain ⟨ia, hia_eq, _⟩ := hd a List.mem_cons_self
    exact (hhead u hu hiu hia_eq).trans (hhead v hv hiv hia_eq).symm

private lemma list_getElem_eq {α : Type*} (l : List α) (i j : ℕ)
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i] = l[j] := by
  subst h; rfl

private lemma extract_interval_path {d : ℕ} (i : Fin d) {lo hi : ℤ} (hlohi : lo ≤ hi)
    (l : List (Fin d → ℤ)) (hne : l ≠ []) (hc : l.IsChain (mooreLatticeGraph d).Adj)
    (hlo : (l.head hne) i ≤ lo) (hhi : hi ≤ (l.getLast hne) i) :
    ∃ (s : List (Fin d → ℤ)) (hs : s ≠ []),
      s.Nodup ∧ (∀ v ∈ s, v ∈ l) ∧ s.IsChain (mooreLatticeGraph d).Adj ∧
      (s.head hs) i = lo ∧ (s.getLast hs) i = hi ∧ (∀ v ∈ s, lo ≤ v i ∧ v i ≤ hi) := by
  classical
  have hlen : 0 < l.length := List.length_pos_of_ne_nil hne
  have hhead_eq : l[0] = l.head hne := (List.head_eq_getElem hne).symm
  have hlast_eq : l[l.length - 1] = l.getLast hne := (List.getLast_eq_getElem hne).symm
  have hadj_step : ∀ k (hk : k + 1 < l.length), (l[k] i - l[k + 1] i).natAbs ≤ 1 := fun k hk ↦
    (intLInfDist_le_iff.mp (mooreLatticeGraph_adj.mp (List.isChain_iff_getElem.mp hc k hk)).le) i
  let S : Finset (Fin l.length) := Finset.univ.filter fun k ↦ l[k.1] i ≤ lo
  have hS_ne : S.Nonempty := ⟨⟨0, hlen⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simpa [hhead_eq] using hlo⟩⟩
  let k₀_fin := S.max' hS_ne
  have hk₀_lt : k₀_fin.1 < l.length := k₀_fin.2
  have hk₀_le : l[k₀_fin.1] i ≤ lo := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
  have hk₀_max : ∀ k (hk : k < l.length), k₀_fin.1 < k → lo < l[k] i := fun k hk hgt ↦ by
    by_contra hle; push Not at hle
    have := S.le_max' ⟨k, hk⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    change k ≤ k₀_fin.1 at this; omega
  by_cases hEq_lohi : lo = hi
  · subst hEq_lohi
    have hk₀_eq : l[k₀_fin.1] i = lo := by
      by_cases hlast : k₀_fin.1 = l.length - 1
      · have h1 : lo ≤ l[k₀_fin.1] i := by
          have := hhi; rw [← hlast_eq] at this; convert this using 2
        omega
      · have h1 := hk₀_max (k₀_fin.1 + 1) (by omega) (by omega)
        have h2 := hadj_step k₀_fin.1 (by omega); omega
    exact ⟨[l[k₀_fin.1]], List.cons_ne_nil _ _, List.nodup_singleton _,
      fun v hv ↦ by rw [List.mem_singleton.mp hv]; exact List.getElem_mem hk₀_lt,
      List.isChain_singleton _, hk₀_eq, hk₀_eq, fun v hv ↦ by
        rw [List.mem_singleton.mp hv, hk₀_eq]; exact ⟨le_rfl, le_rfl⟩⟩
  · have hlt_lohi : lo < hi := lt_of_le_of_ne hlohi hEq_lohi
    have hk₀_last : k₀_fin.1 < l.length - 1 := by
      by_contra hge; have hEq : k₀_fin.1 = l.length - 1 := by omega
      have h1 : hi ≤ l[k₀_fin.1] i := by
        have := hhi; rw [← hlast_eq] at this; convert this using 2
      omega
    have hk₀_eq : l[k₀_fin.1] i = lo := by
      have h1 := hk₀_max (k₀_fin.1 + 1) (by omega) (by omega)
      have h2 := hadj_step k₀_fin.1 (by omega); omega
    let T : Finset (Fin l.length) := Finset.univ.filter fun k ↦ k₀_fin.1 ≤ k.1 ∧ hi ≤ l[k.1] i
    have hT_ne : T.Nonempty := ⟨⟨l.length - 1, Nat.sub_lt hlen Nat.one_pos⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change k₀_fin.1 ≤ l.length - 1; omega,
        by change hi ≤ l[l.length - 1] i; rw [hlast_eq]; exact hhi⟩⟩
    let k₁_fin := T.min' hT_ne
    have hk₁_lt : k₁_fin.1 < l.length := k₁_fin.2
    have hk₁_mem : k₀_fin.1 ≤ k₁_fin.1 ∧ hi ≤ l[k₁_fin.1] i :=
      (Finset.mem_filter.mp (T.min'_mem hT_ne)).2
    have hk₀₁ : k₀_fin.1 < k₁_fin.1 := by
      by_contra hle; have hEq : k₀_fin.1 = k₁_fin.1 := by omega
      have h1 : hi ≤ l[k₀_fin.1] i := by convert hk₁_mem.2 using 2
      omega
    have hk₁_min : ∀ k (hk : k < l.length), k₀_fin.1 ≤ k → k < k₁_fin.1 → l[k] i < hi := by
      intro k hk hge hlt; by_contra hle; push Not at hle
      have := T.min'_le ⟨k, hk⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge, hle⟩)
      change k₁_fin.1 ≤ k at this; omega
    have hk₁_eq : l[k₁_fin.1] i = hi := by
      have h1 := hk₁_min (k₁_fin.1 - 1) (by omega) (by omega) (by omega)
      have h2 := hadj_step (k₁_fin.1 - 1) (by omega)
      rw [list_getElem_eq l (k₁_fin.1 - 1 + 1) k₁_fin.1 (by omega) hk₁_lt (by omega)] at h2
      omega
    let R : Set (Fin d → ℤ) := {v | v ∈ l ∧ lo ≤ v i ∧ v i ≤ hi}
    have hk_R : ∀ k (hk : k₀_fin.1 ≤ k ∧ k ≤ k₁_fin.1), l[k]'(by omega) ∈ R := fun k ⟨hge, hle⟩ ↦
      ⟨List.getElem_mem (by omega),
        by rcases eq_or_lt_of_le hge with rfl | hgt
           · rw [hk₀_eq]
           · exact (hk₀_max k (by omega) hgt).le,
        by rcases eq_or_lt_of_le hle with rfl | hlt
           · rw [hk₁_eq]
           · exact (hk₁_min k (by omega) hge hlt).le⟩
    have hreach : ∀ (m : ℕ) (hm : k₀_fin.1 + m ≤ k₁_fin.1),
        ((mooreLatticeGraph d).induce R).Reachable
          ⟨l[k₀_fin.1], hk_R k₀_fin.1 ⟨le_rfl, hk₀₁.le⟩⟩
          ⟨l[k₀_fin.1 + m]'(by omega), hk_R (k₀_fin.1 + m) ⟨by omega, by omega⟩⟩ := by
      intro m; induction m with
      | zero => intro _; exact Reachable.rfl
      | succ m ih =>
        intro hm
        have hlt_m : k₀_fin.1 + (m + 1) < l.length := by omega
        have hadj : ((mooreLatticeGraph d).induce R).Adj
            ⟨l[k₀_fin.1 + m]'(by omega), hk_R (k₀_fin.1 + m) ⟨by omega, by omega⟩⟩
            ⟨l[k₀_fin.1 + (m + 1)]'hlt_m, hk_R (k₀_fin.1 + (m + 1)) ⟨by omega, by omega⟩⟩ :=
          List.isChain_iff_getElem.mp hc (k₀_fin.1 + m) hlt_m
        exact (ih (by omega)).trans hadj.reachable
    obtain ⟨w_ind⟩ := hreach (k₁_fin.1 - k₀_fin.1) (by omega)
    let w : (mooreLatticeGraph d).Walk l[k₀_fin.1] l[k₁_fin.1] :=
      (w_ind.map (Embedding.induce R).toHom).copy rfl
        (by change l[k₀_fin.1 + (k₁_fin.1 - k₀_fin.1)] = l[k₁_fin.1]
            exact list_getElem_eq l (k₀_fin.1 + (k₁_fin.1 - k₀_fin.1)) k₁_fin.1
              (by omega) hk₁_lt (by omega))
    have hw_mem : ∀ z ∈ w.support, z ∈ R := fun z hz ↦ by
      change z ∈ ((w_ind.map (Embedding.induce R).toHom).copy rfl _).support at hz
      rw [Walk.support_copy, Walk.support_map, List.mem_map] at hz
      obtain ⟨⟨z', hz'⟩, _, rfl⟩ := hz; exact hz'
    obtain ⟨s, hs, hnd, hs_mem, hs_chain, hs_h, hs_l⟩ := bypass_list_properties w hw_mem
    exact ⟨s, hs, hnd, fun v hv ↦ (hs_mem v hv).1, hs_chain,
      by rw [hs_h, hk₀_eq], by rw [hs_l, hk₁_eq], fun v hv ↦ (hs_mem v hv).2⟩

private lemma shift_horiz_crossing {N M K : ℕ} (hN : N = K * M) (dense : Fin N × Fin N → Bool)
    (r : Fin K) {p : List (Fin 2 → ℤ)}
    (hp : IsBoxMooreLRCrossing N M (fun w ↦ horizStripDense hN dense r w = true) p) :
    IsBoxMooreLRCrossing N N (denseAt N dense) (p.map (· + ![0, ((r.1 * M : ℕ) : ℤ)])) := by
  rw [isBoxMooreLRCrossing_iff] at hp ⊢
  obtain ⟨hne, hnd, hmem, hc, hh, hl⟩ := hp
  let sh : Fin 2 → ℤ := ![0, ((r.1 * M : ℕ) : ℤ)]
  refine ⟨by simp [hne], hnd.map (fun _ _ h ↦ add_right_cancel h), ?_, ?_, ?_, ?_⟩
  · intro v hv; rw [List.mem_map] at hv; obtain ⟨w, hw, rfl⟩ := hv
    obtain ⟨hw_box, hw_d⟩ := hmem w hw
    have hmul : r.1 * M + M ≤ K * M := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right M r.isLt
    have hbox : w + sh ∈ inBox N N := by
      rw [mem_inBox_iff] at hw_box ⊢
      simp only [sh, Pi.add_apply, vec2_zero, vec2_one, add_zero]
      exact ⟨hw_box.1, hw_box.2.1, by omega, by omega⟩
    exact ⟨hbox, (horizStripDense_eq_true_iff hN dense r hw_box).mp hw_d⟩
  · rw [List.isChain_map]; refine hc.imp fun a b hadj ↦ ?_
    rw [mooreLatticeGraph_adj, intLInfDist_def, add_sub_add_right_eq_sub]
    exact mooreLatticeGraph_adj.mp hadj
  · rw [List.head_map]; simpa [sh] using hh
  · rw [List.getLast_map]; simpa [sh] using hl

private lemma shift_vert_crossing {N M K : ℕ} (hN : N = K * M) (dense : Fin N × Fin N → Bool)
    (c : Fin K) {q : List (Fin 2 → ℤ)}
    (hq : IsBoxMooreTBCrossing M N (fun w ↦ vertStripDense hN dense c w = true) q) :
    IsBoxMooreTBCrossing N N (denseAt N dense) (q.map (· + ![((c.1 * M : ℕ) : ℤ), 0])) := by
  rw [isBoxMooreTBCrossing_iff] at hq ⊢
  obtain ⟨hne, hnd, hmem, hc, hh, hl⟩ := hq
  let sh : Fin 2 → ℤ := ![((c.1 * M : ℕ) : ℤ), 0]
  refine ⟨by simp [hne], hnd.map (fun _ _ h ↦ add_right_cancel h), ?_, ?_, ?_, ?_⟩
  · intro v hv; rw [List.mem_map] at hv; obtain ⟨w, hw, rfl⟩ := hv
    obtain ⟨hw_box, hw_d⟩ := hmem w hw
    have hmul : c.1 * M + M ≤ K * M := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right M c.isLt
    have hbox : w + sh ∈ inBox N N := by
      rw [mem_inBox_iff] at hw_box ⊢
      simp only [sh, Pi.add_apply, vec2_zero, vec2_one, add_zero]
      exact ⟨by omega, by omega, hw_box.2.2.1, hw_box.2.2.2⟩
    exact ⟨hbox, (vertStripDense_eq_true_iff hN dense c hw_box).mp hw_d⟩
  · rw [List.isChain_map]; refine hc.imp fun a b hadj ↦ ?_
    rw [mooreLatticeGraph_adj, intLInfDist_def, add_sub_add_right_eq_sub]
    exact mooreLatticeGraph_adj.mp hadj
  · rw [List.head_map]; simpa [sh] using hh
  · rw [List.getLast_map]; simpa [sh] using hl

private lemma denseComp_walk {N : ℕ} {dense : Fin N × Fin N → Bool} {a b : Fin N × Fin N}
    (ha : dense a = true) (hb : b ∈ denseComp N dense a) :
    ∃ (l : List (Fin 2 → ℤ)) (hne : l ≠ []), l.IsChain (mooreLatticeGraph 2).Adj ∧
      (∀ v ∈ l, v ∈ inBox N N ∧ denseAt N dense v ∧
        ∃ ij ∈ denseComp N dense a, gridCoord N ij = v) ∧
      l.head hne = gridCoord N a ∧ l.getLast hne = gridCoord N b := by
  obtain ⟨_, _, ⟨w_ind⟩⟩ := mem_denseComp_iff.mp hb
  let f : ((cellMooreGraph N).induce {u | dense u = true}) →g mooreLatticeGraph 2 :=
    ⟨fun x ↦ gridCoord N x.1, fun hadj ↦ cellMooreGraph_adj.mp hadj⟩
  let w : (mooreLatticeGraph 2).Walk (gridCoord N a) (gridCoord N b) := w_ind.map f
  refine ⟨w.support, w.support_ne_nil, w.isChain_adj_support, ?_,
    w.head_support, w.getLast_support⟩
  intro v hv
  change v ∈ (w_ind.map f).support at hv
  rw [Walk.support_map, List.mem_map] at hv
  obtain ⟨⟨ij, hij_d⟩, hij_supp, rfl⟩ := hv
  exact ⟨gridCoord_mem_inBox N ij, ⟨ij, rfl, hij_d⟩, ij,
    mem_denseComp_iff.mpr ⟨ha, hij_d, ⟨w_ind.takeUntil ⟨ij, hij_d⟩ hij_supp⟩⟩, rfl⟩

private lemma strip_interval_of_far {M K x y N : ℕ} (hM : 0 < M) (hN : N = K * M)
    (hy : y < N) (hxy : x + 2 * M ≤ y) :
    x / M + 1 < K ∧ x < (x / M + 1) * M ∧ (x / M + 2) * M ≤ y ∧
      (x / M + 1) * M ≤ (x / M + 2) * M - 1 := by
  have hdm := Nat.div_add_mod x M; rw [Nat.mul_comm M _] at hdm
  have hmod := Nat.mod_lt x hM; have hdm_le := Nat.div_mul_le_self x M
  have hc1 : (x / M + 1) * M = x / M * M + M := by ring
  have hc2 : (x / M + 2) * M = x / M * M + 2 * M := by ring
  have hlt1 : x < (x / M + 1) * M := by omega
  have hle2 : (x / M + 2) * M ≤ y := by omega
  have hcK : x / M + 1 < K := by
    have : (x / M + 2) * M < K * M := lt_of_le_of_lt hle2 (hN ▸ hy)
    nlinarith
  exact ⟨hcK, hlt1, hle2, by omega⟩

/-- **Backbone Component Uniqueness and Isolation**: under `HasBackboneCrossings N M K hN dense`
(`0 < M`, `0 < K`), all horizontal and vertical strip crossings lie in a single dense
`8`-connected component `backboneComp`, and every vertex `z` in any other dense component `T(A)`
satisfies `intLInfDist (gridCoord N A) (gridCoord N z) ≤ 2 * M - 1`. -/
theorem backbone_component_unique_and_isolated {N M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    (hN : N = K * M) {dense : Fin N × Fin N → Bool}
    (hF : HasBackboneCrossings N M K hN dense) :
    ∃ backboneComp : Set (Fin N × Fin N),
      (∃ A₀ : Fin N × Fin N, dense A₀ = true ∧ backboneComp = denseComp N dense A₀) ∧
      (∀ r : Fin K, ∃ p, IsBoxMooreLRCrossing N M
        (fun w ↦ horizStripDense hN dense r w = true) p ∧
        ∀ w ∈ p, ∃ ij ∈ backboneComp, gridCoord N ij = w + ![0, ((r.1 * M : ℕ) : ℤ)]) ∧
      (∀ c : Fin K, ∃ q, IsBoxMooreTBCrossing M N
        (fun w ↦ vertStripDense hN dense c w = true) q ∧
        ∀ w ∈ q, ∃ ij ∈ backboneComp, gridCoord N ij = w + ![((c.1 * M : ℕ) : ℤ), 0]) ∧
      (∀ A z : Fin N × Fin N, dense A = true → denseComp N dense A ≠ backboneComp →
        z ∈ denseComp N dense A → intLInfDist (gridCoord N A) (gridCoord N z) ≤ 2 * M - 1) := by
  let c₀ : Fin K := ⟨0, hK⟩
  obtain ⟨q₀, hq₀⟩ := hF.2 c₀
  let q₀' := q₀.map (· + ![((c₀.1 * M : ℕ) : ℤ), 0])
  have hq₀'_cr := shift_vert_crossing hN dense c₀ hq₀
  have ⟨hne_q₀', _, hmem_q₀', hc_q₀', _, _⟩ := (isBoxMooreTBCrossing_iff _ _ _ _).mp hq₀'_cr
  obtain ⟨A₀, hA₀_eq, hA₀_d⟩ := (hmem_q₀' _ (List.head_mem hne_q₀')).2
  let backboneComp := denseComp N dense A₀
  have hlr_backbone : ∀ (r : Fin K) {p : List (Fin 2 → ℤ)},
      IsBoxMooreLRCrossing N M (fun w ↦ horizStripDense hN dense r w = true) p →
      ∀ w ∈ p, ∃ ij ∈ backboneComp, gridCoord N ij = w + ![0, ((r.1 * M : ℕ) : ℤ)] := by
    intro r p hp w hw
    let p' := p.map (· + ![0, ((r.1 * M : ℕ) : ℤ)])
    have hp'_cr := shift_horiz_crossing hN dense r hp
    have ⟨hne_p', _, hmem_p', hc_p', _, _⟩ := (isBoxMooreLRCrossing_iff _ _ _ _).mp hp'_cr
    obtain ⟨u, hu_p', v, hv_q₀', huv⟩ := mooreLR_touches_mooreTB hp'_cr hq₀'_cr
    obtain ⟨iu, hiu_eq, hiu_d⟩ := (hmem_p' u hu_p').2
    obtain ⟨iv, hiv_eq, hiv_d⟩ := (hmem_q₀' v hv_q₀').2
    have hcomp_uv : denseComp N dense iu = denseComp N dense iv :=
      denseComp_eq_of_adj hiu_d hiv_d (hiu_eq.symm ▸ hiv_eq.symm ▸ huv)
    have hcomp_vA : denseComp N dense iv = backboneComp :=
      denseComp_const_along_mooreList q₀' hne_q₀' hc_q₀' (fun x hx ↦ (hmem_q₀' x hx).2)
        hv_q₀' (List.head_mem hne_q₀') hiv_eq hA₀_eq
    have hw_p' : w + ![0, ((r.1 * M : ℕ) : ℤ)] ∈ p' := List.mem_map.mpr ⟨w, hw, rfl⟩
    obtain ⟨ij, hij_eq, hij_d⟩ := (hmem_p' _ hw_p').2
    have hcomp_ij : denseComp N dense ij = backboneComp :=
      (denseComp_const_along_mooreList p' hne_p' hc_p' (fun x hx ↦ (hmem_p' x hx).2)
        hw_p' hu_p' hij_eq hiu_eq).trans (hcomp_uv.trans hcomp_vA)
    exact ⟨ij, hcomp_ij ▸ self_mem_denseComp hij_d, hij_eq⟩
  have htb_backbone : ∀ (c : Fin K) {q : List (Fin 2 → ℤ)},
      IsBoxMooreTBCrossing M N (fun w ↦ vertStripDense hN dense c w = true) q →
      ∀ w ∈ q, ∃ ij ∈ backboneComp, gridCoord N ij = w + ![((c.1 * M : ℕ) : ℤ), 0] := by
    intro c q hq w hw
    let q' := q.map (· + ![((c.1 * M : ℕ) : ℤ), 0])
    have hq'_cr := shift_vert_crossing hN dense c hq
    have ⟨hne_q', _, hmem_q', hc_q', _, _⟩ := (isBoxMooreTBCrossing_iff _ _ _ _).mp hq'_cr
    obtain ⟨p₀, hp₀⟩ := hF.1 c₀
    have hp₀'_cr := shift_horiz_crossing hN dense c₀ hp₀
    have ⟨hne_p₀', _, hmem_p₀', _, _, _⟩ := (isBoxMooreLRCrossing_iff _ _ _ _).mp hp₀'_cr
    obtain ⟨u, hu_p₀', v, hv_q', huv⟩ := mooreLR_touches_mooreTB hp₀'_cr hq'_cr
    obtain ⟨iu, hiu_eq, hiu_d⟩ := (hmem_p₀' u hu_p₀').2
    obtain ⟨iv, hiv_eq, hiv_d⟩ := (hmem_q' v hv_q').2
    have hcomp_uv : denseComp N dense iv = denseComp N dense iu :=
      (denseComp_eq_of_adj hiu_d hiv_d (hiu_eq.symm ▸ hiv_eq.symm ▸ huv)).symm
    obtain ⟨u₀, hu₀_p₀, hu₀_eq⟩ := List.mem_map.mp hu_p₀'
    obtain ⟨iu', hiu'_back, hiu'_eq⟩ := hlr_backbone c₀ hp₀ u₀ hu₀_p₀
    have hiu_back : iu ∈ backboneComp :=
      (gridCoord_injective N (hiu_eq.trans (hu₀_eq.symm.trans hiu'_eq.symm))) ▸ hiu'_back
    have hw_q' : w + ![((c.1 * M : ℕ) : ℤ), 0] ∈ q' := List.mem_map.mpr ⟨w, hw, rfl⟩
    obtain ⟨ij, hij_eq, hij_d⟩ := (hmem_q' _ hw_q').2
    have hcomp_ij : denseComp N dense ij = backboneComp :=
      (denseComp_const_along_mooreList q' hne_q' hc_q' (fun x hx ↦ (hmem_q' x hx).2)
        hw_q' hv_q' hij_eq hiv_eq).trans (hcomp_uv.trans (denseComp_eq_of_mem hiu_back))
    exact ⟨ij, hcomp_ij ▸ self_mem_denseComp hij_d, hij_eq⟩
  refine ⟨backboneComp, ⟨A₀, hA₀_d, rfl⟩,
    fun r ↦ let ⟨p, hp⟩ := hF.1 r; ⟨p, hp, hlr_backbone r hp⟩,
    fun c ↦ let ⟨q, hq⟩ := hF.2 c; ⟨q, hq, htb_backbone c hq⟩, ?_⟩
  intro A z hA hne_back hz_mem
  by_contra hfar; push Not at hfar
  have hdist_ge : 2 * M ≤ intLInfDist (gridCoord N A) (gridCoord N z) := by omega
  have hcoord_far : 2 * M ≤ ((A.1 : ℤ) - (z.1 : ℤ)).natAbs ∨
      2 * M ≤ ((A.2 : ℤ) - (z.2 : ℤ)).natAbs := by
    obtain ⟨idx, hidx⟩ := exists_natAbs_eq_intLInfNorm (by decide : 0 < 2)
      (gridCoord N A - gridCoord N z)
    rw [← intLInfDist_def] at hidx
    rcases fin2_cases idx with rfl | rfl
    · left; rw [← hidx] at hdist_ge; simpa [gridCoord_apply_zero] using hdist_ge
    · right; rw [← hidx] at hdist_ge; simpa [gridCoord_apply_one] using hdist_ge
  rcases hcoord_far with hx_far | hy_far
  · obtain ⟨a, b, ha_d, hb_mem, hcomp_a, hab_x⟩ :
        ∃ a b : Fin N × Fin N, dense a = true ∧ b ∈ denseComp N dense a ∧
          denseComp N dense a = denseComp N dense A ∧ a.1.1 + 2 * M ≤ b.1.1 := by
      rcases le_or_gt A.1.1 z.1.1 with hle | hlt
      · exact ⟨A, z, hA, hz_mem, rfl, by omega⟩
      · exact ⟨z, A, dense_of_mem_denseComp hz_mem,
          (denseComp_eq_of_mem hz_mem).symm ▸ self_mem_denseComp hA,
          denseComp_eq_of_mem hz_mem, by omega⟩
    obtain ⟨l, hne, hc, hmem, hh, hl⟩ := denseComp_walk ha_d hb_mem
    obtain ⟨hcK, ha_mod, hc1_le, hc_lohi⟩ := strip_interval_of_far hM hN b.1.isLt hab_x
    let c_fin : Fin K := ⟨a.1.1 / M + 1, hcK⟩
    have hc_val : c_fin.1 = a.1.1 / M + 1 := rfl
    have hc_add : c_fin.1 + 1 = a.1.1 / M + 2 := by omega
    let lo : ℤ := ((c_fin.1 * M : ℕ) : ℤ); let hi : ℤ := (((c_fin.1 + 1) * M - 1 : ℕ) : ℤ)
    obtain ⟨s, hs, hnd, hs_mem, hs_chain, hs_h, hs_l, hs_bd⟩ :=
      extract_interval_path 0 (lo := lo) (hi := hi)
        (by simp only [lo, hi, hc_val]; exact_mod_cast hc_lohi)
        l hne hc
        (by rw [hh, gridCoord_apply_zero]; simp only [lo, hc_val]; exact_mod_cast ha_mod.le)
        (by rw [hl, gridCoord_apply_zero]; simp only [hi, hc_add]
            exact_mod_cast le_trans (Nat.sub_le _ _) hc1_le)
    let sh : Fin 2 → ℤ := ![-lo, 0]
    let s' := s.map (· + sh)
    have hstepM : ((c_fin.1 + 1) * M - 1 : ℕ) + 1 = c_fin.1 * M + M := by
      simp [Nat.add_mul]; omega
    have hs' : IsBoxMooreLRCrossing M N (fun w ↦ vertStripDense hN dense c_fin w = true) s' := by
      rw [isBoxMooreLRCrossing_iff]
      refine ⟨by simp [s', hs], hnd.map (fun _ _ h ↦ add_right_cancel h), ?_, ?_, ?_, ?_⟩
      · intro w hw; rw [List.mem_map] at hw; obtain ⟨v, hv, rfl⟩ := hw
        obtain ⟨hv_box, _, _⟩ := hmem v (hs_mem v hv); have hbd := hs_bd v hv
        have hbox : v + sh ∈ inBox M N := by
          rw [mem_inBox_iff] at hv_box ⊢
          simp only [sh, Pi.add_apply, vec2_zero, vec2_one, add_zero, lo] at hbd ⊢; omega
        refine ⟨hbox, (vertStripDense_eq_true_iff hN dense c_fin hbox).mpr ?_⟩
        have hsum : v + sh + ![((c_fin.1 * M : ℕ) : ℤ), 0] = v :=
          vec2_eq_iff.mpr ⟨by simp only [sh, lo, Pi.add_apply, vec2_zero]; ring,
            by simp only [sh, Pi.add_apply, vec2_one, add_zero]⟩
        rwa [hsum]
      · rw [List.isChain_map]; refine hs_chain.imp fun x y hadj ↦ ?_
        rw [mooreLatticeGraph_adj, intLInfDist_def, add_sub_add_right_eq_sub]
        exact mooreLatticeGraph_adj.mp hadj
      · rw [List.head_map]; simp [sh, hs_h]
      · rw [List.getLast_map]; simp only [sh, Pi.add_apply, vec2_zero, hs_l, lo, hi]; omega
    obtain ⟨qc, hqc⟩ := hF.2 c_fin
    obtain ⟨u, hu_s', v, hv_qc, huv⟩ := mooreLR_touches_mooreTB hs' hqc
    rw [List.mem_map] at hu_s'; obtain ⟨u₀, hu₀_s, rfl⟩ := hu_s'
    obtain ⟨_, _, iu, hiu_a, hiu_eq⟩ := hmem u₀ (hs_mem u₀ hu₀_s)
    obtain ⟨iv, hiv_back, hiv_eq⟩ := htb_backbone c_fin hqc v hv_qc
    have hdist_uv : intLInfDist (gridCoord N iu) (gridCoord N iv) ≤ 1 := by
      rw [hiu_eq, hiv_eq, intLInfDist_def]
      have hdiff : u₀ - (v + ![((c_fin.1 * M : ℕ) : ℤ), 0]) = (u₀ + sh) - v :=
        vec2_eq_iff.mpr ⟨by simp only [sh, lo, Pi.sub_apply, Pi.add_apply, vec2_zero]; ring,
          by simp only [sh, Pi.sub_apply, Pi.add_apply, vec2_one, add_zero]⟩
      rw [hdiff, ← intLInfDist_def]; exact huv
    have hcomp_eq := denseComp_eq_of_adj (dense_of_mem_denseComp hiu_a)
      (dense_of_mem_denseComp hiv_back) hdist_uv
    exact hne_back (by
      rw [← hcomp_a, ← denseComp_eq_of_mem hiu_a, hcomp_eq]; exact denseComp_eq_of_mem hiv_back)
  · obtain ⟨a, b, ha_d, hb_mem, hcomp_a, hab_y⟩ :
        ∃ a b : Fin N × Fin N, dense a = true ∧ b ∈ denseComp N dense a ∧
          denseComp N dense a = denseComp N dense A ∧ a.2.1 + 2 * M ≤ b.2.1 := by
      rcases le_or_gt A.2.1 z.2.1 with hle | hlt
      · exact ⟨A, z, hA, hz_mem, rfl, by omega⟩
      · exact ⟨z, A, dense_of_mem_denseComp hz_mem,
          (denseComp_eq_of_mem hz_mem).symm ▸ self_mem_denseComp hA,
          denseComp_eq_of_mem hz_mem, by omega⟩
    obtain ⟨l, hne, hc, hmem, hh, hl⟩ := denseComp_walk ha_d hb_mem
    obtain ⟨hrK, ha_mod, hr1_le, hr_lohi⟩ := strip_interval_of_far hM hN b.2.isLt hab_y
    let r_fin : Fin K := ⟨a.2.1 / M + 1, hrK⟩
    have hr_val : r_fin.1 = a.2.1 / M + 1 := rfl
    have hr_add : r_fin.1 + 1 = a.2.1 / M + 2 := by omega
    let lo : ℤ := ((r_fin.1 * M : ℕ) : ℤ); let hi : ℤ := (((r_fin.1 + 1) * M - 1 : ℕ) : ℤ)
    obtain ⟨s, hs, hnd, hs_mem, hs_chain, hs_h, hs_l, hs_bd⟩ :=
      extract_interval_path 1 (lo := lo) (hi := hi)
        (by simp only [lo, hi, hr_val]; exact_mod_cast hr_lohi)
        l hne hc
        (by rw [hh, gridCoord_apply_one]; simp only [lo, hr_val]; exact_mod_cast ha_mod.le)
        (by rw [hl, gridCoord_apply_one]; simp only [hi, hr_add]
            exact_mod_cast le_trans (Nat.sub_le _ _) hr1_le)
    let sh : Fin 2 → ℤ := ![0, -lo]
    let s' := s.reverse.map (· + sh)
    have hstepM : ((r_fin.1 + 1) * M - 1 : ℕ) + 1 = r_fin.1 * M + M := by
      simp [Nat.add_mul]; omega
    have hs' : IsBoxMooreTBCrossing N M
        (fun w ↦ horizStripDense hN dense r_fin w = true) s' := by
      rw [isBoxMooreTBCrossing_iff]
      refine ⟨by simp [s', hs],
        (List.nodup_reverse.mpr hnd).map (fun _ _ h ↦ add_right_cancel h), ?_, ?_, ?_, ?_⟩
      · intro w hw; rw [List.mem_map] at hw; obtain ⟨v, hv, rfl⟩ := hw
        rw [List.mem_reverse] at hv
        obtain ⟨hv_box, _, _⟩ := hmem v (hs_mem v hv); have hbd := hs_bd v hv
        have hbox : v + sh ∈ inBox N M := by
          rw [mem_inBox_iff] at hv_box ⊢
          simp only [sh, Pi.add_apply, vec2_zero, vec2_one, add_zero, lo] at hbd ⊢; omega
        refine ⟨hbox, (horizStripDense_eq_true_iff hN dense r_fin hbox).mpr ?_⟩
        have hsum : v + sh + ![0, ((r_fin.1 * M : ℕ) : ℤ)] = v :=
          vec2_eq_iff.mpr ⟨by simp only [sh, Pi.add_apply, vec2_zero, add_zero],
            by simp only [sh, lo, Pi.add_apply, vec2_one]; ring⟩
        rwa [hsum]
      · rw [List.isChain_map, List.isChain_reverse]; refine hs_chain.imp fun x y hadj ↦ ?_
        rw [mooreLatticeGraph_adj, intLInfDist_def, add_sub_add_right_eq_sub]
        exact mooreLatticeGraph_adj.mp hadj.symm
      · rw [List.head_map, List.head_reverse]
        simp only [sh, Pi.add_apply, vec2_one, hs_l, lo, hi]; omega
      · rw [List.getLast_map, List.getLast_reverse]; simp [sh, hs_h]
    obtain ⟨pr, hpr⟩ := hF.1 r_fin
    obtain ⟨u, hu_pr, v, hv_s', huv⟩ := mooreLR_touches_mooreTB hpr hs'
    rw [List.mem_map] at hv_s'; obtain ⟨v₀, hv₀_rev, rfl⟩ := hv_s'
    rw [List.mem_reverse] at hv₀_rev
    obtain ⟨_, _, iv, hiv_a, hiv_eq⟩ := hmem v₀ (hs_mem v₀ hv₀_rev)
    obtain ⟨iu, hiu_back, hiu_eq⟩ := hlr_backbone r_fin hpr u hu_pr
    have hdist_uv : intLInfDist (gridCoord N iu) (gridCoord N iv) ≤ 1 := by
      rw [hiu_eq, hiv_eq, intLInfDist_def]
      have hdiff : (u + ![0, ((r_fin.1 * M : ℕ) : ℤ)]) - v₀ = u - (v₀ + sh) :=
        vec2_eq_iff.mpr ⟨by simp only [sh, Pi.sub_apply, Pi.add_apply, vec2_zero, add_zero],
          by simp only [sh, lo, Pi.sub_apply, Pi.add_apply, vec2_one]; ring⟩
      rw [hdiff, ← intLInfDist_def]; exact huv
    have hcomp_eq := denseComp_eq_of_adj (dense_of_mem_denseComp hiu_back)
      (dense_of_mem_denseComp hiv_a) hdist_uv
    exact hne_back (by
      rw [← hcomp_a, ← denseComp_eq_of_mem hiv_a, ← hcomp_eq]; exact denseComp_eq_of_mem hiu_back)

end BackboneUniquenessAndIsolation

end Papers.arxiv_2112_05641
