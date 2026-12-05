module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zequn Lv, Mei Lu, "Rainbow Independent Sets
   in Cycles", arXiv:2103.05202, https://arxiv.org/abs/2103.05202. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05202.Defs
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cycle Bijection and Equivalence of Theorem 1 and Theorem 2

This module formalizes the bijection $f : \mathbb{Z}_{2s+1} \to \mathbb{Z}_{2s+1}$ given by
$f(j) = 2j - 1 \pmod{2s+1}$ from Section 1 (`main.tex:118-119`) of Zequn Lv and Mei Lu,
"Rainbow Independent Sets in Cycles" (`arXiv:2103.05202`), proving:
- `cycleBijection`: the explicit bijection $f(j) = 2j - 1 \pmod{2s+1}$,
- `isNIndepSet_cycleGraph_iff_isConsecutiveArc`: a vertex subset $I$ of $C_{2s+1}$ is an
  independent $s$-set iff $f^{-1}(I)$ consists of $s$ consecutive vertices on $C_{2s+1}$,
- `isConsecutiveArc_iff_exists_path`: a vertex subset of $C_{2s+1}$ is a consecutive $s$-arc iff
  its elements can be ordered as an $s$-vertex path in $C_{2s+1}$,
- `theorem1_iff_theorem2`: the equivalence between Theorem 1 and (repaired) Theorem 2.
-/

namespace Papers.arxiv_2103_05202

public section

open SimpleGraph

/-- The bijection $f : \mathbb{Z}_{2s+1} \to \mathbb{Z}_{2s+1}$, $f(j) = 2j - 1 \pmod{2s+1}$
(`main.tex:118`), represented on `Fin (2 * s + 1)`. Its inverse is
$u \mapsto (s + 1)(u + 1) \pmod{2s+1}$. -/
def cycleBijection (s : ℕ) : Fin (2 * s + 1) ≃ Fin (2 * s + 1) where
  toFun j := ⟨(2 * j.val + 2 * s) % (2 * s + 1), Nat.mod_lt _ (by omega)⟩
  invFun u := ⟨((s + 1) * (u.val + 1)) % (2 * s + 1), Nat.mod_lt _ (by omega)⟩
  left_inv j := by
    apply Fin.ext
    dsimp
    have h1 : (s + 1) * ((2 * j.val + 2 * s) % (2 * s + 1) + 1) ≡
        (s + 1) * (2 * j.val + 2 * s + 1) [MOD 2 * s + 1] :=
      Nat.ModEq.mul_left (s + 1) (Nat.ModEq.add_right 1 (Nat.mod_modEq _ _))
    have h2 : (s + 1) * (2 * j.val + 2 * s + 1) = (2 * s + 1) * (j.val + s + 1) + j.val := by
      ring
    calc (s + 1) * ((2 * j.val + 2 * s) % (2 * s + 1) + 1) % (2 * s + 1)
        = (s + 1) * (2 * j.val + 2 * s + 1) % (2 * s + 1) := h1
      _ = ((2 * s + 1) * (j.val + s + 1) + j.val) % (2 * s + 1) := by rw [h2]
      _ = j.val % (2 * s + 1) := Nat.mul_add_mod _ _ _
      _ = j.val := Nat.mod_eq_of_lt j.isLt
  right_inv u := by
    apply Fin.ext
    dsimp
    have h1 : 2 * (((s + 1) * (u.val + 1)) % (2 * s + 1)) + 2 * s ≡
        2 * ((s + 1) * (u.val + 1)) + 2 * s [MOD 2 * s + 1] :=
      Nat.ModEq.add_right (2 * s) (Nat.ModEq.mul_left 2 (Nat.mod_modEq _ _))
    have h2 : 2 * ((s + 1) * (u.val + 1)) + 2 * s = (2 * s + 1) * (u.val + 2) + u.val := by
      ring
    calc (2 * (((s + 1) * (u.val + 1)) % (2 * s + 1)) + 2 * s) % (2 * s + 1)
        = (2 * ((s + 1) * (u.val + 1)) + 2 * s) % (2 * s + 1) := h1
      _ = ((2 * s + 1) * (u.val + 2) + u.val) % (2 * s + 1) := by rw [h2]
      _ = u.val % (2 * s + 1) := Nat.mul_add_mod _ _ _
      _ = u.val := Nat.mod_eq_of_lt u.isLt

@[simp]
lemma cycleBijection_apply_val (s : ℕ) (j : Fin (2 * s + 1)) :
    (cycleBijection s j).val = (2 * j.val + 2 * s) % (2 * s + 1) := by
  unfold cycleBijection; rfl

@[simp]
lemma cycleBijection_symm_apply_val (s : ℕ) (u : Fin (2 * s + 1)) :
    ((cycleBijection s).symm u).val = ((s + 1) * (u.val + 1)) % (2 * s + 1) := by
  unfold cycleBijection; rfl

/-- `cycleBijection s j = 2 * j - 1` in `Fin (2 * s + 1)`. -/
lemma cycleBijection_eq_two_mul_sub_one (s : ℕ) (j : Fin (2 * s + 1)) :
    cycleBijection s j = 2 * j - 1 := by
  rcases s with _ | s'
  · apply Fin.ext; omega
  · apply Fin.ext
    rw [cycleBijection_apply_val, Fin.val_sub, Fin.val_mul]
    have h2 : (2 : Fin (2 * (s' + 1) + 1)).val = 2 := by
      change 2 % (2 * (s' + 1) + 1) = 2
      exact Nat.mod_eq_of_lt (by omega)
    have h1 : (1 : Fin (2 * (s' + 1) + 1)).val = 1 := by
      change 1 % (2 * (s' + 1) + 1) = 1
      exact Nat.mod_eq_of_lt (by omega)
    rw [h2, h1]
    have hsub : 2 * (s' + 1) + 1 - 1 = 2 * (s' + 1) := by omega
    rw [hsub]
    simp [Nat.add_comm]

/-- Shifting by `k` before applying `cycleBijection s` shifts the output by `2 * k` mod `2s+1`. -/
lemma cycleBijection_add_val (s : ℕ) (a : Fin (2 * s + 1)) (k : ℕ) (hk : k < 2 * s + 1) :
    (cycleBijection s (a + ⟨k, hk⟩)).val =
      ((cycleBijection s a).val + 2 * k) % (2 * s + 1) := by
  rw [cycleBijection_apply_val, cycleBijection_apply_val, Fin.val_add]
  dsimp
  have h1 : 2 * ((a.val + k) % (2 * s + 1)) + 2 * s ≡
      2 * (a.val + k) + 2 * s [MOD 2 * s + 1] :=
    Nat.ModEq.add_right _ (Nat.ModEq.mul_left 2 (Nat.mod_modEq _ _))
  have h2 : (2 * a.val + 2 * s) % (2 * s + 1) + 2 * k ≡
      (2 * a.val + 2 * s) + 2 * k [MOD 2 * s + 1] :=
    Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
  have h3 : 2 * (a.val + k) + 2 * s = (2 * a.val + 2 * s) + 2 * k := by omega
  exact h1.trans (by rw [h3]; exact h2.symm)

/-- Adding `1` modulo `2s + 1` on `Fin (2 * s + 1)`. -/
private def succFin (s : ℕ) (x : Fin (2 * s + 1)) : Fin (2 * s + 1) :=
  ⟨(x.val + 1) % (2 * s + 1), Nat.mod_lt _ (by omega)⟩

private lemma succFin_injective (s : ℕ) : Function.Injective (succFin s) := by
  intro x y h
  have hv := congrArg Fin.val h
  simp only [succFin] at hv
  apply Fin.ext
  have hx := x.isLt
  have hy := y.isLt
  by_cases h1 : x.val + 1 < 2 * s + 1 <;> by_cases h2 : y.val + 1 < 2 * s + 1
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv
    omega
  · have h2' : y.val + 1 = 2 * s + 1 := by omega
    rw [Nat.mod_eq_of_lt h1, h2', Nat.mod_self] at hv
    omega
  · have h1' : x.val + 1 = 2 * s + 1 := by omega
    rw [h1', Nat.mod_self, Nat.mod_eq_of_lt h2] at hv
    omega
  · omega

private lemma adj_succFin {s : ℕ} (hs : 1 ≤ s) (x : Fin (2 * s + 1)) :
    (cycleGraph (2 * s + 1)).Adj x (succFin s x) := by
  rw [cycleGraph_adj']
  right
  rw [Fin.val_sub]
  simp only [succFin]
  have hx := x.isLt
  by_cases h1 : x.val + 1 < 2 * s + 1
  · rw [Nat.mod_eq_of_lt h1]
    have h2 : 2 * s + 1 - x.val + (x.val + 1) = (2 * s + 1) + 1 := by omega
    rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · have h1' : x.val = 2 * s := by omega
    rw [h1']
    have h2 : 2 * s + 1 - 2 * s + (2 * s + 1) % (2 * s + 1) = 1 := by
      rw [Nat.mod_self]
      omega
    rw [h2, Nat.mod_eq_of_lt (by omega)]

/-- The image of a consecutive `s`-arc under `cycleBijection s` is an independent `s`-set in
`cycleGraph (2 * s + 1)`. -/
theorem isNIndepSet_cycleGraph_image_consecutiveArc (s : ℕ) (a : Fin (2 * s + 1)) :
    (cycleGraph (2 * s + 1)).IsNIndepSet s ((consecutiveArc s a).image (cycleBijection s)) := by
  refine ⟨?_, ?_⟩
  · intro u hu v hv huv hadj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j₁, rfl⟩ := mem_consecutiveArc.mp hx
    obtain ⟨j₂, rfl⟩ := mem_consecutiveArc.mp hy
    rw [cycleGraph_adj'] at hadj
    have haux : ∀ (i₁ i₂ : Fin s),
        ((cycleBijection s (a + ⟨i₁.val, by omega⟩) -
          cycleBijection s (a + ⟨i₂.val, by omega⟩)).val ≠ 1) := by
      intro i₁ i₂ hdiff
      rw [Fin.val_sub, cycleBijection_add_val, cycleBijection_add_val] at hdiff
      let m := 2 * s + 1
      let c := (cycleBijection s a).val
      have hdiff' : (m - (c + 2 * i₂.val) % m + (c + 2 * i₁.val) % m) % m = 1 := hdiff
      have hm_pos : 0 < m := by omega
      have hhi1 : i₁.val < s := i₁.isLt
      have hhi2 : i₂.val < s := i₂.isLt
      have h1 : (c + 2 * i₁.val) % m < m := Nat.mod_lt _ hm_pos
      have h2 : (c + 2 * i₂.val) % m < m := Nat.mod_lt _ hm_pos
      have hdm1 := Nat.div_add_mod (c + 2 * i₁.val) m
      have hdm2 := Nat.div_add_mod (c + 2 * i₂.val) m
      have hdm3 := Nat.div_add_mod (m - (c + 2 * i₂.val) % m + (c + 2 * i₁.val) % m) m
      rw [hdiff'] at hdm3
      -- From hdm1, hdm2, hdm3: 2 * i₁ - 2 * i₂ ≡ 1 (mod m) in ℤ
      have hint : ((2 * i₁.val : ℤ) - 2 * i₂.val) - 1 =
          (m : ℤ) * (((c + 2 * i₁.val) / m : ℤ) - ((c + 2 * i₂.val) / m : ℤ) +
            ((m - (c + 2 * i₂.val) % m + (c + 2 * i₁.val) % m) / m : ℤ) - 1) := by
        have hz1 : (m : ℤ) * ((c + 2 * i₁.val) / m : ℤ) + ((c + 2 * i₁.val) % m : ℤ) =
            (c : ℤ) + 2 * i₁.val := by exact_mod_cast hdm1
        have hz2 : (m : ℤ) * ((c + 2 * i₂.val) / m : ℤ) + ((c + 2 * i₂.val) % m : ℤ) =
            (c : ℤ) + 2 * i₂.val := by exact_mod_cast hdm2
        have hz3 : (m : ℤ) * ((m - (c + 2 * i₂.val) % m + (c + 2 * i₁.val) % m) / m : ℤ) + 1 =
            (m : ℤ) - ((c + 2 * i₂.val) % m : ℤ) + ((c + 2 * i₁.val) % m : ℤ) := by
          have hsub : ((m - (c + 2 * i₂.val) % m : ℕ) : ℤ) =
              (m : ℤ) - ((c + 2 * i₂.val) % m : ℤ) :=
            Nat.cast_sub (le_of_lt h2)
          have hcast : ((m * ((m - (c + 2 * i₂.val) % m + (c + 2 * i₁.val) % m) / m) + 1 : ℕ) : ℤ)
              = ((m - (c + 2 * i₂.val) % m + (c + 2 * i₁.val) % m : ℕ) : ℤ) := by
            exact_mod_cast hdm3
          push_cast at hcast
          rw [hsub] at hcast
          exact hcast
        linarith
      set q : ℤ := ((c + 2 * i₁.val) / m : ℤ) - ((c + 2 * i₂.val) / m : ℤ) +
        ((m - (c + 2 * i₂.val) % m + (c + 2 * i₁.val) % m) / m : ℤ) - 1
      have hq_bounds : -1 < q ∧ q < 1 := by
        constructor
        · by_contra hle
          push Not at hle
          have : (m : ℤ) * q ≤ -(m : ℤ) := by nlinarith
          omega
        · by_contra hge
          push Not at hge
          have : (m : ℤ) ≤ (m : ℤ) * q := by nlinarith
          omega
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hint
      omega
    rcases hadj with h | h
    · exact haux j₁ j₂ h
    · exact haux j₂ j₁ h
  · rw [Finset.card_image_of_injective _ (cycleBijection s).injective, card_consecutiveArc]

/-- Every independent `s`-set `I` in `cycleGraph (2 * s + 1)` maps under `(cycleBijection s).symm`
to a consecutive `s`-arc (`main.tex:118`). -/
theorem isConsecutiveArc_of_isNIndepSet_cycleGraph {s : ℕ} {I : Finset (Fin (2 * s + 1))}
    (hI : (cycleGraph (2 * s + 1)).IsNIndepSet s I) :
    IsConsecutiveArc s (I.image (cycleBijection s).symm) := by
  rw [isConsecutiveArc_iff]
  rcases eq_or_ne s 0 with rfl | hs0
  · refine ⟨0, ?_⟩
    have hIempty : I = ∅ := Finset.card_eq_zero.mp hI.card_eq
    simp [hIempty, consecutiveArc_def]
  have hs : 1 ≤ s := Nat.pos_of_ne_zero hs0
  have hdisj : Disjoint I (I.image (succFin s)) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy'
    have hadj := adj_succFin hs x
    exact hI.isIndepSet hx hy hadj.ne hadj
  have hcard_union : (I ∪ I.image (succFin s)).card = 2 * s := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (succFin_injective s), hI.card_eq]
    omega
  have hcard_compl : (Finset.univ \ (I ∪ I.image (succFin s))).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hcard_union]
    omega
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hcard_compl
  have hc_not_union : c ∉ I ∪ I.image (succFin s) := by
    have hc_mem : c ∈ Finset.univ \ (I ∪ I.image (succFin s)) := by
      rw [hc_eq]
      exact Finset.mem_singleton_self c
    exact (Finset.mem_sdiff.mp hc_mem).2
  have hc_not_I : c ∉ I := fun h => hc_not_union (Finset.mem_union_left _ h)
  have hcover : ∀ x : Fin (2 * s + 1), x ≠ c → x ∈ I ∨ x ∈ I.image (succFin s) := by
    intro x hxc
    by_contra hnot
    push Not at hnot
    have hx_mem : x ∈ Finset.univ \ (I ∪ I.image (succFin s)) := by
      rw [Finset.mem_sdiff]
      exact ⟨Finset.mem_univ _, by simp [hnot]⟩
    rw [hc_eq, Finset.mem_singleton] at hx_mem
    exact hxc hx_mem
  let pt : ℕ → Fin (2 * s + 1) := fun k => ⟨(c.val + k) % (2 * s + 1), Nat.mod_lt _ (by omega)⟩
  have hpt_succ : ∀ k, succFin s (pt k) = pt (k + 1) := by
    intro k
    apply Fin.ext
    simp [succFin, pt, Nat.add_assoc]
  have hpt_ne_c : ∀ k, 1 ≤ k → k < 2 * s + 1 → pt k ≠ c := by
    intro k hk1 hk2 heq
    have hv := congrArg Fin.val heq
    simp only [pt] at hv
    have hc := c.isLt
    by_cases hlt : c.val + k < 2 * s + 1
    · rw [Nat.mod_eq_of_lt hlt] at hv
      omega
    · have hmod : (c.val + k) % (2 * s + 1) = c.val + k - (2 * s + 1) := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hv
      omega
  have hind : ∀ j : ℕ, j < s → pt (2 * j) ∉ I ∧ pt (2 * j + 1) ∈ I := by
    intro j
    induction j with
    | zero =>
      intro _
      have hpt0 : pt 0 = c := by
        apply Fin.ext
        simp [pt, Nat.mod_eq_of_lt c.isLt]
      refine ⟨by simpa [hpt0] using hc_not_I, ?_⟩
      rcases hcover (pt 1) (hpt_ne_c 1 (by omega) (by omega)) with h | h
      · exact h
      · obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp h
        have hx0 : x = pt 0 := succFin_injective s (by rw [hxeq, hpt_succ 0])
        rw [hx0, hpt0] at hx
        exact absurd hx hc_not_I
    | succ j ih =>
      intro hj
      have hprev := (ih (by omega)).2
      have heven : pt (2 * (j + 1)) ∉ I := by
        intro hmem
        have hadj : (cycleGraph (2 * s + 1)).Adj (pt (2 * j + 1)) (pt (2 * (j + 1))) := by
          have hstep : succFin s (pt (2 * j + 1)) = pt (2 * (j + 1)) := by
            rw [hpt_succ]
            congr 1
          rw [← hstep]
          exact adj_succFin hs _
        exact hI.isIndepSet hprev hmem hadj.ne hadj
      refine ⟨heven, ?_⟩
      rcases hcover (pt (2 * (j + 1) + 1))
          (hpt_ne_c (2 * (j + 1) + 1) (by omega) (by omega)) with h | h
      · exact h
      · obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp h
        have hx0 : x = pt (2 * (j + 1)) :=
          succFin_injective s (by rw [hxeq, hpt_succ])
        rw [hx0] at hx
        exact absurd hx heven
  let a : Fin (2 * s + 1) := (cycleBijection s).symm (pt 1)
  have hbij_pt : ∀ j : Fin s, cycleBijection s (a + ⟨j.val, by omega⟩) = pt (2 * j.val + 1) := by
    intro j
    apply Fin.ext
    rw [cycleBijection_add_val, Equiv.apply_symm_apply]
    have hadd : c.val + 1 + 2 * j.val = c.val + (2 * j.val + 1) := by omega
    simp [pt, hadd]
  have hsub : (consecutiveArc s a).image (cycleBijection s) ⊆ I := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j, rfl⟩ := mem_consecutiveArc.mp hu
    rw [hbij_pt j]
    exact (hind j.val j.isLt).2
  have heq : (consecutiveArc s a).image (cycleBijection s) = I := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injective _ (cycleBijection s).injective,
      card_consecutiveArc, hI.card_eq]
  refine ⟨a, ?_⟩
  rw [← heq]
  ext u
  simp [Finset.mem_image]

/-- Equivalence characterization (`main.tex:118`): a subset `I` of `C_{2s+1}` is an independent
`s`-set iff `I.image (cycleBijection s).symm` is a consecutive `s`-arc. -/
theorem isNIndepSet_cycleGraph_iff_isConsecutiveArc {s : ℕ} {I : Finset (Fin (2 * s + 1))} :
    (cycleGraph (2 * s + 1)).IsNIndepSet s I ↔
      IsConsecutiveArc s (I.image (cycleBijection s).symm) := by
  constructor
  · exact isConsecutiveArc_of_isNIndepSet_cycleGraph
  · intro h
    rw [isConsecutiveArc_iff] at h
    obtain ⟨a, ha⟩ := h
    have hIeq : I = (consecutiveArc s a).image (cycleBijection s) := by
      rw [← ha]
      ext v
      simp [Finset.mem_image]
    rw [hIeq]
    exact isNIndepSet_cycleGraph_image_consecutiveArc s a

/-- An injective sequence `x : Fin s ↪ Fin (2 * s + 1)` forms a path of length `s - 1` on
`cycleGraph (2 * s + 1)` if consecutive entries are adjacent. -/
def IsConsecutivePath (s : ℕ) (x : Fin s ↪ Fin (2 * s + 1)) : Prop :=
  ∀ j : Fin (s - 1),
    (cycleGraph (2 * s + 1)).Adj (x ⟨j.val, by omega⟩) (x ⟨j.val + 1, by omega⟩)

lemma isConsecutivePath_def (s : ℕ) (x : Fin s ↪ Fin (2 * s + 1)) :
    IsConsecutivePath s x =
      ∀ j : Fin (s - 1),
        (cycleGraph (2 * s + 1)).Adj (x ⟨j.val, by omega⟩) (x ⟨j.val + 1, by omega⟩) := by
  unfold IsConsecutivePath; rfl

@[simp]
lemma isConsecutivePath_iff {s : ℕ} {x : Fin s ↪ Fin (2 * s + 1)} :
    IsConsecutivePath s x ↔
      ∀ j : Fin (s - 1),
        (cycleGraph (2 * s + 1)).Adj (x ⟨j.val, by omega⟩) (x ⟨j.val + 1, by omega⟩) :=
  Iff.rfl

/-- Adding `1` to `a + ⟨k, _⟩` gives `a + ⟨k + 1, _⟩` in `Fin (2 * s + 1)`. -/
private lemma add_fin_succ {s : ℕ} (a : Fin (2 * s + 1)) {k : ℕ} (hk : k + 1 < 2 * s + 1) :
    a + ⟨k + 1, hk⟩ = succFin s (a + ⟨k, by omega⟩) := by
  apply Fin.ext
  simp [succFin, Fin.val_add, Nat.add_assoc]

/-- Subtracting `1` modulo `2s + 1` on `Fin (2 * s + 1)`. -/
private def predFin (s : ℕ) (x : Fin (2 * s + 1)) : Fin (2 * s + 1) :=
  ⟨(x.val + 2 * s) % (2 * s + 1), Nat.mod_lt _ (by omega)⟩

private lemma succFin_predFin (s : ℕ) (x : Fin (2 * s + 1)) :
    succFin s (predFin s x) = x := by
  apply Fin.ext
  simp only [succFin, predFin]
  have hmod : (x.val + 2 * s) % (2 * s + 1) + 1 ≡ (x.val + 2 * s) + 1 [MOD 2 * s + 1] :=
    Nat.ModEq.add_right 1 (Nat.mod_modEq _ _)
  have h : x.val + 2 * s + 1 = x.val + (2 * s + 1) := by omega
  calc ((x.val + 2 * s) % (2 * s + 1) + 1) % (2 * s + 1)
      = (x.val + 2 * s + 1) % (2 * s + 1) := hmod
    _ = (x.val + (2 * s + 1)) % (2 * s + 1) := by rw [h]
    _ = x.val % (2 * s + 1) := Nat.add_mod_right _ _
    _ = x.val := Nat.mod_eq_of_lt x.isLt

private lemma predFin_succFin (s : ℕ) (x : Fin (2 * s + 1)) :
    predFin s (succFin s x) = x := by
  apply Fin.ext
  simp only [succFin, predFin]
  have hmod : (x.val + 1) % (2 * s + 1) + 2 * s ≡ (x.val + 1) + 2 * s [MOD 2 * s + 1] :=
    Nat.ModEq.add_right (2 * s) (Nat.mod_modEq _ _)
  have h : x.val + 1 + 2 * s = x.val + (2 * s + 1) := by omega
  calc ((x.val + 1) % (2 * s + 1) + 2 * s) % (2 * s + 1)
      = (x.val + 1 + 2 * s) % (2 * s + 1) := hmod
    _ = (x.val + (2 * s + 1)) % (2 * s + 1) := by rw [h]
    _ = x.val % (2 * s + 1) := Nat.add_mod_right _ _
    _ = x.val := Nat.mod_eq_of_lt x.isLt

private lemma adj_iff_eq_succ_or_pred {s : ℕ} (hs : 1 ≤ s) {u v : Fin (2 * s + 1)} :
    (cycleGraph (2 * s + 1)).Adj u v ↔ v = succFin s u ∨ v = predFin s u := by
  rw [cycleGraph_adj']
  have hsub1 : ∀ x y : Fin (2 * s + 1), (x - y).val = 1 ↔ x = succFin s y := by
    intro x y
    constructor
    · intro h
      rw [Fin.val_sub] at h
      apply Fin.ext
      simp only [succFin]
      have hx := x.isLt
      have hy := y.isLt
      by_cases hle : y.val ≤ x.val
      · have h1 : 2 * s + 1 - y.val + x.val = (2 * s + 1) + (x.val - y.val) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h
        have hlt : y.val + 1 < 2 * s + 1 := by omega
        rw [Nat.mod_eq_of_lt hlt]
        omega
      · have h1 : 2 * s + 1 - y.val + x.val < 2 * s + 1 := by omega
        rw [Nat.mod_eq_of_lt h1] at h
        have hy_eq : y.val = 2 * s := by omega
        have hx_eq : x.val = 0 := by omega
        rw [hy_eq, hx_eq, Nat.mod_self]
    · rintro rfl
      rw [Fin.val_sub]
      simp only [succFin]
      have hy := y.isLt
      by_cases h1 : y.val + 1 < 2 * s + 1
      · rw [Nat.mod_eq_of_lt h1]
        have h2 : 2 * s + 1 - y.val + (y.val + 1) = (2 * s + 1) + 1 := by omega
        rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      · have h1' : y.val = 2 * s := by omega
        rw [h1', Nat.mod_self]
        have h2 : 2 * s + 1 - 2 * s + 0 = 1 := by omega
        rw [h2, Nat.mod_eq_of_lt (by omega)]
  constructor
  · rintro (h | h)
    · right
      have h' := (hsub1 u v).mp h
      rw [h', predFin_succFin]
    · left
      exact (hsub1 v u).mp h
  · rintro (rfl | rfl)
    · right
      exact (hsub1 _ _).mpr rfl
    · left
      exact (hsub1 _ _).mpr (succFin_predFin s u).symm

/-- A vertex subset of `C_{2s+1}` is a consecutive `s`-arc iff it is the image of an injective
`s`-vertex path on `C_{2s+1}`. -/
theorem isConsecutiveArc_iff_exists_path {s : ℕ} {R : Finset (Fin (2 * s + 1))} :
    IsConsecutiveArc s R ↔
      ∃ x : Fin s ↪ Fin (2 * s + 1), IsConsecutivePath s x ∧ R = Finset.univ.map x := by
  rw [isConsecutiveArc_iff]
  constructor
  · rintro ⟨a, rfl⟩
    have hinj : Function.Injective (fun j : Fin s => a + ⟨j.val, by omega⟩) := by
      intro j₁ j₂ h
      have hv := congrArg Fin.val h
      simp only [Fin.val_add] at hv
      have h1 := j₁.isLt
      have h2 := j₂.isLt
      have ha := a.isLt
      apply Fin.ext
      by_cases c1 : a.val + j₁.val < 2 * s + 1 <;> by_cases c2 : a.val + j₂.val < 2 * s + 1
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; omega
      · have m2 : (a.val + j₂.val) % (2 * s + 1) = a.val + j₂.val - (2 * s + 1) := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt c1, m2] at hv; omega
      · have m1 : (a.val + j₁.val) % (2 * s + 1) = a.val + j₁.val - (2 * s + 1) := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [m1, Nat.mod_eq_of_lt c2] at hv; omega
      · have m1 : (a.val + j₁.val) % (2 * s + 1) = a.val + j₁.val - (2 * s + 1) := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have m2 : (a.val + j₂.val) % (2 * s + 1) = a.val + j₂.val - (2 * s + 1) := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [m1, m2] at hv; omega
    refine ⟨⟨fun j => a + ⟨j.val, by omega⟩, hinj⟩, ?_, ?_⟩
    · rw [isConsecutivePath_iff]
      intro j
      dsimp
      have hj : j.val < s - 1 := j.isLt
      rw [add_fin_succ a (by omega)]
      exact adj_succFin (by omega) _
    · ext v
      simp [consecutiveArc_def]
  · rintro ⟨x, hx, rfl⟩
    rw [isConsecutivePath_iff] at hx
    by_cases hs0 : s = 0
    · subst hs0
      refine ⟨0, ?_⟩
      ext v
      simp [consecutiveArc_def]
    by_cases hs1 : s = 1
    · subst hs1
      refine ⟨x 0, ?_⟩
      ext v
      simp [consecutiveArc_def]
    have hs2 : 2 ≤ s := by omega
    have hge1 : 1 ≤ s := by omega
    have hadj0 : (cycleGraph (2 * s + 1)).Adj (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) :=
      hx ⟨0, by omega⟩
    rw [adj_iff_eq_succ_or_pred hge1] at hadj0
    rcases hadj0 with hstep | hstep
    · -- Forward path: x k = x 0 + k
      have hfwd : ∀ (k : ℕ) (hk : k < s), x ⟨k, hk⟩ = x ⟨0, by omega⟩ + ⟨k, by omega⟩ := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ih =>
          intro hk
          rcases k with _ | k'
          · apply Fin.ext; simp
          · rcases k' with _ | k''
            · rw [hstep, add_fin_succ _ (by omega)]
              congr 1
              apply Fin.ext; simp
            · have hadj : (cycleGraph (2 * s + 1)).Adj
                  (x ⟨k'' + 1, by omega⟩) (x ⟨k'' + 2, hk⟩) := hx ⟨k'' + 1, by omega⟩
              rw [adj_iff_eq_succ_or_pred hge1] at hadj
              rcases hadj with h1 | h2
              · rw [h1, ih (k'' + 1) (by omega) (by omega), ← add_fin_succ _ (by omega)]
              · exfalso
                have hprev : predFin s (x ⟨k'' + 1, by omega⟩) = x ⟨k'', by omega⟩ := by
                  rw [ih (k'' + 1) (by omega) (by omega), add_fin_succ _ (by omega),
                    predFin_succFin, ← ih k'' (by omega) (by omega)]
                have heq : x ⟨k'' + 2, hk⟩ = x ⟨k'', by omega⟩ := h2.trans hprev
                have hfin := congrArg Fin.val (x.injective heq)
                dsimp at hfin
                omega
      refine ⟨x ⟨0, by omega⟩, ?_⟩
      ext v
      simp only [Finset.mem_map, Finset.mem_univ, true_and, mem_consecutiveArc]
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨j, (hfwd j.val j.isLt).symm⟩
      · rintro ⟨j, rfl⟩
        exact ⟨j, hfwd j.val j.isLt⟩
    · -- Backward path: x (k + 1) = predFin s (x k)
      have hbwd_step : ∀ (k : ℕ) (hk : k + 1 < s),
          x ⟨k + 1, hk⟩ = predFin s (x ⟨k, by omega⟩) := by
        intro k
        induction k with
        | zero =>
          intro _
          exact hstep
        | succ k ih =>
          intro hk
          have hadj : (cycleGraph (2 * s + 1)).Adj
              (x ⟨k + 1, by omega⟩) (x ⟨k + 2, hk⟩) := hx ⟨k + 1, by omega⟩
          rw [adj_iff_eq_succ_or_pred hge1] at hadj
          rcases hadj with h1 | h2
          · exfalso
            have hprev : succFin s (x ⟨k + 1, by omega⟩) = x ⟨k, by omega⟩ := by
              rw [ih (by omega), succFin_predFin]
            have heq : x ⟨k + 2, hk⟩ = x ⟨k, by omega⟩ := h1.trans hprev
            have hfin := congrArg Fin.val (x.injective heq)
            dsimp at hfin
            omega
          · exact h2
      have hrev : ∀ (d : ℕ) (hd : d < s),
          x ⟨s - 1 - d, by omega⟩ = x ⟨s - 1, by omega⟩ + ⟨d, by omega⟩ := by
        intro d
        induction d with
        | zero =>
          intro _
          apply Fin.ext; simp
        | succ d ih =>
          intro hd
          have h1 : x ⟨s - 1 - d, by omega⟩ =
              predFin s (x ⟨s - 1 - (d + 1), by omega⟩) := by
            have := hbwd_step (s - 1 - (d + 1)) (by omega)
            have hidx : s - 1 - (d + 1) + 1 = s - 1 - d := by omega
            simpa [hidx] using this
          have h2 : succFin s (x ⟨s - 1 - d, by omega⟩) = x ⟨s - 1 - (d + 1), by omega⟩ := by
            rw [h1, succFin_predFin]
          rw [← h2, ih (by omega), ← add_fin_succ _ (by omega)]
      refine ⟨x ⟨s - 1, by omega⟩, ?_⟩
      ext v
      simp only [Finset.mem_map, Finset.mem_univ, true_and, mem_consecutiveArc]
      constructor
      · rintro ⟨j, rfl⟩
        refine ⟨⟨s - 1 - j.val, by omega⟩, ?_⟩
        have := hrev (s - 1 - j.val) (by omega)
        have hidx : s - 1 - (s - 1 - j.val) = j.val := by omega
        simpa [hidx] using this.symm
      · rintro ⟨j, rfl⟩
        exact ⟨⟨s - 1 - j.val, by omega⟩, hrev j.val j.isLt⟩

/-- Statement of Theorem 1 (`main.tex:115`) for parameter `s`. -/
def Theorem1Statement (s : ℕ) : Prop :=
  HasRainbowIndepProp (cycleGraph (2 * s + 1)) s s s

lemma theorem1Statement_def (s : ℕ) :
    Theorem1Statement s = HasRainbowIndepProp (cycleGraph (2 * s + 1)) s s s := by
  unfold Theorem1Statement; rfl

@[simp]
lemma theorem1Statement_iff {s : ℕ} :
    Theorem1Statement s ↔ HasRainbowIndepProp (cycleGraph (2 * s + 1)) s s s :=
  Iff.rfl

/-- Statement of Theorem 2 (`main.tex:123-125`, with the permutation index `x j ∈ V (π j)`
repairing the `x_{i_j} ∈ V_j` subscript typo; see `README.md#formalization-notes`). -/
def Theorem2Statement (s : ℕ) : Prop :=
  ∀ V : Fin s → Finset (Fin (2 * s + 1)), (∀ i, IsConsecutiveArc s (V i)) →
    ∃ (π : Equiv.Perm (Fin s)) (x : Fin s ↪ Fin (2 * s + 1)),
      (∀ j, x j ∈ V (π j)) ∧ IsConsecutivePath s x

lemma theorem2Statement_def (s : ℕ) :
    Theorem2Statement s =
      ∀ V : Fin s → Finset (Fin (2 * s + 1)), (∀ i, IsConsecutiveArc s (V i)) →
        ∃ (π : Equiv.Perm (Fin s)) (x : Fin s ↪ Fin (2 * s + 1)),
          (∀ j, x j ∈ V (π j)) ∧ IsConsecutivePath s x := by
  unfold Theorem2Statement; rfl

@[simp]
lemma theorem2Statement_iff {s : ℕ} :
    Theorem2Statement s ↔
      ∀ V : Fin s → Finset (Fin (2 * s + 1)), (∀ i, IsConsecutiveArc s (V i)) →
        ∃ (π : Equiv.Perm (Fin s)) (x : Fin s ↪ Fin (2 * s + 1)),
          (∀ j, x j ∈ V (π j)) ∧ IsConsecutivePath s x :=
  Iff.rfl

/-- Equivalence of Theorem 1 and Theorem 2 via `cycleBijection` (`main.tex:119`). -/
theorem theorem1_iff_theorem2 (s : ℕ) :
    Theorem1Statement s ↔ Theorem2Statement s := by
  rw [theorem1Statement_iff, hasRainbowIndepProp_iff, theorem2Statement_iff]
  constructor
  · intro h1 V hV
    let I : Fin s → Finset (Fin (2 * s + 1)) := fun i => (V i).image (cycleBijection s)
    have hI : ∀ i, (cycleGraph (2 * s + 1)).IsNIndepSet s (I i) := by
      intro i
      rw [isNIndepSet_cycleGraph_iff_isConsecutiveArc]
      have heq : (I i).image (cycleBijection s).symm = V i := by
        ext u
        simp [I, Finset.mem_image]
      rw [heq]
      exact hV i
    obtain ⟨R, hR⟩ := h1 I hI
    rw [isNRainbowIndepSet_iff] at hR
    obtain ⟨hR_indep, hR_rain⟩ := hR
    let R' : Finset (Fin (2 * s + 1)) := R.image (cycleBijection s).symm
    have hR'_arc : IsConsecutiveArc s R' :=
      isConsecutiveArc_of_isNIndepSet_cycleGraph hR_indep
    obtain ⟨x, hx_path, hR'_eq⟩ := isConsecutiveArc_iff_exists_path.mp hR'_arc
    have hR'_rain : IsRainbowSet V R' := by
      have hmap := isRainbowSet_map_equiv (cycleBijection s).symm hR_rain
      have hVeq : (fun i => (I i).image (cycleBijection s).symm) = V := by
        funext i
        ext u
        simp [I, Finset.mem_image]
      simpa [R', hVeq] using hmap
    rw [isRainbowSet_iff] at hR'_rain
    obtain ⟨φ, hφ⟩ := hR'_rain
    have hx_mem : ∀ j : Fin s, x j ∈ R' := by
      intro j
      rw [hR'_eq]
      exact Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
    let ψ : Fin s → Fin s := fun j => φ ⟨x j, hx_mem j⟩
    have hψ_inj : Function.Injective ψ := by
      intro j₁ j₂ h
      have hsub := φ.injective h
      exact x.injective (congrArg Subtype.val hsub)
    let π : Equiv.Perm (Fin s) := Equiv.ofBijective ψ (Finite.injective_iff_bijective.mp hψ_inj)
    refine ⟨π, x, ?_, hx_path⟩
    intro j
    exact hφ ⟨x j, hx_mem j⟩
  · intro h2 I hI
    let V : Fin s → Finset (Fin (2 * s + 1)) := fun i => (I i).image (cycleBijection s).symm
    have hV : ∀ i, IsConsecutiveArc s (V i) :=
      fun i => isConsecutiveArc_of_isNIndepSet_cycleGraph (hI i)
    obtain ⟨π, x, hx_mem, hx_path⟩ := h2 V hV
    let R' : Finset (Fin (2 * s + 1)) := Finset.univ.map x
    have hR'_arc : IsConsecutiveArc s R' :=
      isConsecutiveArc_iff_exists_path.mpr ⟨x, hx_path, rfl⟩
    have hR'_rain : IsRainbowSet V R' := by
      rw [isRainbowSet_iff]
      have hex : ∀ u : R', ∃ j : Fin s, x j = u.1 := by
        intro u
        obtain ⟨j, _, hj⟩ := Finset.mem_map.mp u.2
        exact ⟨j, hj⟩
      choose j hj using hex
      have hφ_inj : Function.Injective (fun u : R' => π (j u)) := by
        intro u₁ u₂ h
        have hj_eq : j u₁ = j u₂ := π.injective h
        apply Subtype.ext
        rw [← hj u₁, ← hj u₂, hj_eq]
      refine ⟨⟨fun u => π (j u), hφ_inj⟩, ?_⟩
      intro u
      rw [← hj u]
      exact hx_mem (j u)
    let R : Finset (Fin (2 * s + 1)) := R'.image (cycleBijection s)
    refine ⟨R, ?_⟩
    rw [isNRainbowIndepSet_iff]
    refine ⟨?_, ?_⟩
    · rw [isNIndepSet_cycleGraph_iff_isConsecutiveArc]
      have hReq : R.image (cycleBijection s).symm = R' := by
        ext u
        simp [R, Finset.mem_image]
      rw [hReq]
      exact hR'_arc
    · have hmap := isRainbowSet_map_equiv (cycleBijection s) hR'_rain
      have hIeq : (fun i => (V i).image (cycleBijection s)) = I := by
        funext i
        ext u
        simp [V, Finset.mem_image]
      simpa [R, hIeq] using hmap

end

end Papers.arxiv_2103_05202
