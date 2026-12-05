module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baiwei Guo, Orcun Karaca, Sepide Azhdari,
   Maryam Kamgarpour, Giancarlo Ferrari-Trecate, "Actuator Placement for Structural
   Controllability beyond Strong Connectivity and towards Robustness", arXiv:2104.01850,
   https://arxiv.org/abs/2104.01850. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01850.CactusDefs

import PaperLib.Optimization.Control.Controllability.Hautus

/-!
# Bud-Cycle Spectral Separation for the Cactus Realization Matrix

This module proves the bud-cycle spectral separation lemmas for the exponentially weighted cactus
realization matrix `cactusMatrix pred σ L` (`arXiv:2104.01850`, Section II-B, citing Lin 1974,
Theorem 1).

1. **Cycle disjointness and left-eigenvector recurrence**:
   disjointness of distinct bud cycles (`cactusCycle_disjoint_of_ne`), entry-wise expansion of the
   complex left-eigenvector equation (`cactusMatrix_eig_expanded`), one-step recurrence along a
   bud cycle (`cactusCycle_step_eq`), telescoping across one full bud period
   (`cactusCycle_telescoping`), and vanishing on cycles whose bridge entries vanish when
   `‖lam‖ ≠ cactusCycleWeight |V| t` (`cactusCycle_zero_of_bridge_zero`).
2. **Stem acyclicity and bud-parent tree propagation**:
   acyclicity of stem predecessor paths (`cactusStem_acyclic`), the bud-parent relation
   `CactusBudParent` (`cactusBudParent_def`, `cactusBudParent_lt`), linearity of bud-ancestry chains
   (`cactusBudAnc_le`, `cactusBudAnc_linear`), vanishing off the ancestor chain of the maximal
   active cycle (`cactusBud_not_anc_zero`), and nonvanishing along that ancestor chain
   (`cactusBud_anc_ne_zero`).

## Main declarations

* `cactusCycle_disjoint_of_ne`, `cactusMatrix_eig_expanded`, `cactusCycle_step_eq`,
  `cactusCycle_telescoping`, `cactusCycle_zero_of_bridge_zero`.
* `cactusStem_acyclic`, `CactusBudParent`, `cactusBudParent_def`, `cactusBudParent_lt`,
  `cactusBudAnc_le`, `cactusBudAnc_linear`, `cactusBud_not_anc_zero`, `cactusBud_anc_ne_zero`.

## Source correspondence

* `root.tex`, Section II-B
  (``): spectral separation across bud cycles in the
  controllability proof of Lin's structural controllability theorem.

## Formalization Notes

None.
-/

public section

open Finset Function Matrix Relation

namespace Papers.arxiv_2104_01850

section CactusBudSeparation
variable {V : Type*}

/-- Distinct bud cycles in a valid cactus construction list `L` are pairwise disjoint. -/
theorem cactusCycle_disjoint_of_ne [Fintype V] [DecidableEq V] {pred : V → Option V}
    {σ : Equiv.Perm {u : V // ¬ InStem pred u}} {L : List ({u : V // ¬ InStem pred u} × V)}
    (hinv : ∀ i : Fin L.length,
      Disjoint (cactusBudCycle σ (L[i.1]).1) (cactusReached σ (L.take i.1)) ∧
      (L[i.1]).2 ∈ cactusReached σ (L.take i.1))
    {t₁ t₂ : Fin L.length} (hne : t₁ ≠ t₂) :
    Disjoint (cactusBudCycle σ (L[t₁.1]).1) (cactusBudCycle σ (L[t₂.1]).1) := by
  rcases lt_trichotomy t₁.1 t₂.1 with hlt | heq | hgt
  · have hd := (hinv t₂).1
    rw [cactusReached_def, Finset.disjoint_union_right, Finset.disjoint_biUnion_right] at hd
    have hmem : L[t₁.1] ∈ (L.take t₂.1).toFinset :=
      List.mem_toFinset.mpr (List.mem_take_iff_getElem.mpr ⟨t₁.1, by omega, rfl⟩)
    exact (hd.2 L[t₁.1] hmem).symm
  · exact (hne (Fin.ext heq)).elim
  · have hd := (hinv t₁).1
    rw [cactusReached_def, Finset.disjoint_union_right, Finset.disjoint_biUnion_right] at hd
    have hmem : L[t₂.1] ∈ (L.take t₁.1).toFinset :=
      List.mem_toFinset.mpr (List.mem_take_iff_getElem.mpr ⟨t₂.1, by omega, rfl⟩)
    exact hd.2 L[t₂.1] hmem

/-- Coordinate-wise expansion of the complex left-eigenvector equation
`(cactusMatrix pred σ L)ᵀ *ᵥ w = lam • w` at vertex `u`. -/
theorem cactusMatrix_eig_expanded [Fintype V] [DecidableEq V]
    {pred : V → Option V}
    {σ : Equiv.Perm {u : V // ¬ InStem pred u}}
    {L : List ({u : V // ¬ InStem pred u} × V)} {lam : ℂ} {w : V → ℂ}
    (hAw : (cactusMatrix pred σ L)ᵀ.map (algebraMap ℝ ℂ) *ᵥ w = lam • w) (u : V) :
    (∑ z : V, (if pred z = some u then
      @ite _ (InStem pred z) (Classical.propDecidable _) (1 : ℂ)
        (∑ t : Fin L.length,
          if z ∈ cactusBudCycle σ (L[t.1]).1 then
            algebraMap ℝ ℂ (cactusCycleWeight (Fintype.card V) t.1)
          else 0)
    else 0) * w z) +
    (∑ t : Fin L.length, if u = (L[t.1]).2 then w ((L[t.1]).1).1 else 0) = lam * w u := by
  classical
  have heig : (∑ z : V, algebraMap ℝ ℂ (cactusMatrix pred σ L z u) * w z) = lam * w u := by
    have := congrFun hAw u
    simpa [mulVec, dotProduct, Matrix.map_apply, transpose_apply, Pi.smul_apply,
      smul_eq_mul] using this
  rw [← heig]
  simp_rw [cactusMatrix_apply]
  simp only [map_add, add_mul, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun z _ ↦ ?_
    split_ifs with hp hst
    · simp
    · simp only [map_sum, apply_ite (algebraMap ℝ ℂ), map_zero]
    · simp
  · simp only [map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hu : u = (L[t.1]).2
    · subst hu
      rw [Finset.sum_eq_single ((L[t.1]).1).1]
      · simp
      · intro z _ hz; simp [hz]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp [hu]

/-- One-step left-eigenvector relation between consecutive vertices `((σ ^ k) b).1` and
`((σ ^ (k + 1)) b).1` along the `t`-th bud cycle. -/
theorem cactusCycle_step_eq [Fintype V] [DecidableEq V]
    {pred : V → Option V}
    {σ : Equiv.Perm {u : V // ¬ InStem pred u}}
    {L : List ({u : V // ¬ InStem pred u} × V)} {lam : ℂ} {w : V → ℂ}
    (hpred_inj : ∀ {u₁ u₂ z : V}, pred u₁ = some z → pred u₂ = some z → u₁ = u₂)
    (hσ_spec : ∀ u : {u : V // ¬ InStem pred u}, pred u.1 = some (σ u).1)
    (hdisj : ∀ {t₁ t₂ : Fin L.length}, t₁ ≠ t₂ →
      Disjoint (cactusBudCycle σ (L[t₁.1]).1) (cactusBudCycle σ (L[t₂.1]).1))
    (heig : ∀ u : V,
      (∑ z : V, (if pred z = some u then
        @ite _ (InStem pred z) (Classical.propDecidable _) (1 : ℂ)
          (∑ t : Fin L.length,
            if z ∈ cactusBudCycle σ (L[t.1]).1 then
              algebraMap ℝ ℂ (cactusCycleWeight (Fintype.card V) t.1)
            else 0)
      else 0) * w z) +
      (∑ t : Fin L.length, if u = (L[t.1]).2 then w ((L[t.1]).1).1 else 0) = lam * w u)
    (t : Fin L.length) (k : ℕ) :
    algebraMap ℝ ℂ (cactusCycleWeight (Fintype.card V) t.1) * w (((σ ^ k) (L[t.1]).1).1) +
    (∑ t' : Fin L.length,
      if (((σ ^ (k + 1)) (L[t.1]).1).1) = (L[t'.1]).2 then w ((L[t'.1]).1).1 else 0) =
    lam * w (((σ ^ (k + 1)) (L[t.1]).1).1) := by
  let u_prev := (σ ^ k) (L[t.1]).1
  let u_next := (σ ^ (k + 1)) (L[t.1]).1
  have hu_prev_mem : u_prev.1 ∈ cactusBudCycle σ (L[t.1]).1 :=
    cactusBudCycle_pow_mem σ (L[t.1]).1 k
  have hpred_prev : pred u_prev.1 = some u_next.1 := by
    have : u_next = σ u_prev := by simp [u_next, u_prev, pow_succ']
    rw [this]; exact hσ_spec u_prev
  classical
  have h1 :
      (∑ z : V, (if pred z = some u_next.1 then
        @ite _ (InStem pred z) (Classical.propDecidable _) (1 : ℂ)
          (∑ t' : Fin L.length,
            if z ∈ cactusBudCycle σ (L[t'.1]).1 then
              algebraMap ℝ ℂ (cactusCycleWeight (Fintype.card V) t'.1)
            else 0)
      else 0) * w z) =
      algebraMap ℝ ℂ (cactusCycleWeight (Fintype.card V) t.1) * w u_prev.1 := by
    rw [Finset.sum_eq_single u_prev.1]
    · simp only [hpred_prev, ↓reduceIte]
      rw [ite_eq_right_iff.mpr (fun h ↦ (u_prev.2 h).elim)]
      rw [Finset.sum_eq_single t]
      · simp [hu_prev_mem]
      · intro t' _ ht't
        have hnot : u_prev.1 ∉ cactusBudCycle σ (L[t'.1]).1 :=
          Finset.disjoint_left.mp (hdisj ht't.symm) hu_prev_mem
        simp [hnot]
      · intro ht; exact (ht (Finset.mem_univ t)).elim
    · intro z _ hz
      by_cases hp : pred z = some u_next.1
      · exfalso; exact hz (hpred_inj hp hpred_prev)
      · simp [hp]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have heig_u := heig u_next.1
  rwa [h1] at heig_u

/-- Telescoping identity around one full period `p = cactusBudPeriod σ (L[t.1]).1` of the `t`-th
bud cycle, expressing `(lam ^ p - c ^ p) * w b` in terms of incoming bridge weights. -/
theorem cactusCycle_telescoping [Fintype V] [DecidableEq V]
    {pred : V → Option V} {σ : Equiv.Perm {u : V // ¬ InStem pred u}}
    {L : List ({u : V // ¬ InStem pred u} × V)} {lam : ℂ} {w : V → ℂ}
    (hstep : ∀ (t : Fin L.length) (k : ℕ),
      algebraMap ℝ ℂ (cactusCycleWeight (Fintype.card V) t.1) * w (((σ ^ k) (L[t.1]).1).1) +
      (∑ t' : Fin L.length,
        if (((σ ^ (k + 1)) (L[t.1]).1).1) = (L[t'.1]).2 then w ((L[t'.1]).1).1 else 0) =
      lam * w (((σ ^ (k + 1)) (L[t.1]).1).1))
    (t : Fin L.length) :
    let p := cactusBudPeriod σ (L[t.1]).1
    let c := algebraMap ℝ ℂ (cactusCycleWeight (Fintype.card V) t.1)
    (lam ^ p - c ^ p) * w ((L[t.1]).1).1 =
    ∑ k ∈ Finset.range p, c ^ (p - 1 - k) * lam ^ k *
      (∑ t' : Fin L.length,
        if (((σ ^ (k + 1)) (L[t.1]).1).1) = (L[t'.1]).2 then w ((L[t'.1]).1).1 else 0) := by
  intro p c
  have hrec : ∀ d : ℕ,
      lam ^ d * w (((σ ^ d) (L[t.1]).1).1) =
      c ^ d * w ((L[t.1]).1).1 +
      ∑ k ∈ Finset.range d, c ^ (d - 1 - k) * lam ^ k *
        (∑ t' : Fin L.length,
          if (((σ ^ (k + 1)) (L[t.1]).1).1) = (L[t'.1]).2 then w ((L[t'.1]).1).1 else 0) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      have hst := hstep t d
      have hsum_eq :
          c * (∑ k ∈ Finset.range d, c ^ (d - 1 - k) * lam ^ k *
            (∑ t' : Fin L.length,
              if (((σ ^ (k + 1)) (L[t.1]).1).1) = (L[t'.1]).2 then w ((L[t'.1]).1).1 else 0)) =
          (∑ k ∈ Finset.range d, c ^ (d - k) * lam ^ k *
            (∑ t' : Fin L.length,
              if (((σ ^ (k + 1)) (L[t.1]).1).1) = (L[t'.1]).2 then w ((L[t'.1]).1).1 else 0)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_lt : k < d := Finset.mem_range.mp hk
        have hexp : d - k = (d - 1 - k) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      calc lam ^ (d + 1) * w (((σ ^ (d + 1)) (L[t.1]).1).1)
          = lam ^ d * (lam * w (((σ ^ (d + 1)) (L[t.1]).1).1)) := by ring
        _ = lam ^ d * (c * w (((σ ^ d) (L[t.1]).1).1) +
              ∑ t' : Fin L.length,
                if (((σ ^ (d + 1)) (L[t.1]).1).1) = (L[t'.1]).2 then
                  w ((L[t'.1]).1).1
                else 0) := by
              rw [← hst]
        _ = c * (lam ^ d * w (((σ ^ d) (L[t.1]).1).1)) +
              lam ^ d * (∑ t' : Fin L.length,
                if (((σ ^ (d + 1)) (L[t.1]).1).1) = (L[t'.1]).2 then
                  w ((L[t'.1]).1).1
                else 0) := by
              ring
        _ = c * (c ^ d * w ((L[t.1]).1).1 +
              ∑ k ∈ Finset.range d, c ^ (d - 1 - k) * lam ^ k *
                (∑ t' : Fin L.length,
                  if (((σ ^ (k + 1)) (L[t.1]).1).1) = (L[t'.1]).2 then
                    w ((L[t'.1]).1).1
                  else 0)) +
              lam ^ d * (∑ t' : Fin L.length,
                if (((σ ^ (d + 1)) (L[t.1]).1).1) = (L[t'.1]).2 then
                  w ((L[t'.1]).1).1
                else 0) := by
              rw [ih]
        _ = c ^ (d + 1) * w ((L[t.1]).1).1 +
              c * (∑ k ∈ Finset.range d, c ^ (d - 1 - k) * lam ^ k *
                (∑ t' : Fin L.length,
                  if (((σ ^ (k + 1)) (L[t.1]).1).1) = (L[t'.1]).2 then
                    w ((L[t'.1]).1).1
                  else 0)) +
              lam ^ d * (∑ t' : Fin L.length,
                if (((σ ^ (d + 1)) (L[t.1]).1).1) = (L[t'.1]).2 then
                  w ((L[t'.1]).1).1
                else 0) := by
              ring
        _ = c ^ (d + 1) * w ((L[t.1]).1).1 +
              ((∑ k ∈ Finset.range d, c ^ (d - k) * lam ^ k *
                (∑ t' : Fin L.length,
                  if (((σ ^ (k + 1)) (L[t.1]).1).1) = (L[t'.1]).2 then
                    w ((L[t'.1]).1).1
                  else 0)) +
              lam ^ d *
                (∑ t' : Fin L.length,
                  if (((σ ^ (d + 1)) (L[t.1]).1).1) = (L[t'.1]).2 then
                    w ((L[t'.1]).1).1
                  else 0)) := by
              rw [hsum_eq, add_assoc]
  have hp_eq := hrec p
  have hper : ((σ ^ p) (L[t.1]).1).1 = ((L[t.1]).1).1 :=
    congrArg Subtype.val (cactusBudPeriod_pow_eq σ (L[t.1]).1)
  rw [hper] at hp_eq
  linear_combination hp_eq

/-- If `lam ≠ 0`, `‖lam‖ ≠ cactusCycleWeight |V| t`, and all incoming bridge contributions along
the `t`-th bud cycle vanish, then `w` vanishes identically on the `t`-th bud cycle. -/
theorem cactusCycle_zero_of_bridge_zero [Fintype V] [DecidableEq V]
    {pred : V → Option V} {σ : Equiv.Perm {u : V // ¬ InStem pred u}}
    {L : List ({u : V // ¬ InStem pred u} × V)} {lam : ℂ} {w : V → ℂ}
    (hstep : ∀ (t : Fin L.length) (k : ℕ),
      algebraMap ℝ ℂ (cactusCycleWeight (Fintype.card V) t.1) * w (((σ ^ k) (L[t.1]).1).1) +
      (∑ t' : Fin L.length,
        if (((σ ^ (k + 1)) (L[t.1]).1).1) = (L[t'.1]).2 then w ((L[t'.1]).1).1 else 0) =
      lam * w (((σ ^ (k + 1)) (L[t.1]).1).1))
    (hlam_ne : lam ≠ 0) (t : Fin L.length)
    (hnorm_ne : ‖lam‖ ≠ cactusCycleWeight (Fintype.card V) t.1)
    (hbridge : ∀ y ∈ cactusBudCycle σ (L[t.1]).1,
      (∑ t' : Fin L.length, if y = (L[t'.1]).2 then w ((L[t'.1]).1).1 else 0) = 0) :
    ∀ y ∈ cactusBudCycle σ (L[t.1]).1, w y = 0 := by
  let p := cactusBudPeriod σ (L[t.1]).1
  let c := algebraMap ℝ ℂ (cactusCycleWeight (Fintype.card V) t.1)
  have hp_pos : 0 < p := cactusBudPeriod_pos σ (L[t.1]).1
  have hcw_pos : 0 < cactusCycleWeight (Fintype.card V) t.1 := by
    rw [cactusCycleWeight_def]; positivity
  have htel := cactusCycle_telescoping hstep t
  dsimp only at htel
  have hrhs0 :
      (∑ k ∈ Finset.range p, c ^ (p - 1 - k) * lam ^ k *
        (∑ t' : Fin L.length,
          if (((σ ^ (k + 1)) (L[t.1]).1).1) = (L[t'.1]).2 then w ((L[t'.1]).1).1 else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    rw [hbridge _ (cactusBudCycle_pow_mem σ (L[t.1]).1 (k + 1)), mul_zero]
  rw [hrhs0] at htel
  have hpow_ne : lam ^ p - c ^ p ≠ 0 := by
    intro hsub
    have heq : lam ^ p = c ^ p := sub_eq_zero.mp hsub
    have hnorm_eq : ‖lam‖ ^ p = (cactusCycleWeight (Fintype.card V) t.1) ^ p := by
      have := congrArg norm heq
      simpa [c, Complex.norm_pow, Complex.norm_real, abs_of_pos hcw_pos] using this
    exact hnorm_ne ((pow_left_inj₀ (norm_nonneg lam) hcw_pos.le hp_pos.ne').mp hnorm_eq)
  have hb0 : w ((L[t.1]).1).1 = 0 := (mul_eq_zero.mp htel).resolve_left hpow_ne
  have hpow0 : ∀ k : ℕ, w (((σ ^ k) (L[t.1]).1).1) = 0 := by
    intro k
    induction k with
    | zero => simpa using hb0
    | succ k ih =>
      have hst := hstep t k
      rw [ih, mul_zero, hbridge _ (cactusBudCycle_pow_mem σ (L[t.1]).1 (k + 1)), add_zero] at hst
      exact (mul_eq_zero.mp hst.symm).resolve_left hlam_ne
  intro y hy
  rw [cactusBudCycle_def] at hy
  rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
  exact hpow0 k

/-- Stem predecessor paths are acyclic: no vertex in a stem reaches itself in one or more steps
under `pred`. -/
theorem cactusStem_acyclic {pred : V → Option V} {x y : V}
    (htr : Relation.TransGen (fun c p ↦ pred c = some p) x y) (hx : InStem pred x) : x ≠ y := by
  intro hxy
  subst hxy
  have haux :
      ∀ u : V, InStem pred u → Relation.TransGen (fun c p ↦ pred c = some p) u u → False := by
    intro u hu
    refine InStem.induction (pred := pred)
      (motive := fun u ↦ Relation.TransGen (fun c p ↦ pred c = some p) u u → False)
      (fun h0 h ↦ ?_) (fun hup _ ih h ↦ ?_) hu
    · obtain ⟨z, huz, _⟩ := Relation.TransGen.head'_iff.mp h
      rw [h0] at huz; cases huz
    · rcases Relation.TransGen.head'_iff.mp h with ⟨z, huz, hzp⟩
      rw [hup] at huz; cases huz
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hzp with rfl | htr'
      · exact ih (.single hup)
      · exact ih (htr'.tail hup)
  exact haux x hx htr

/-- Bud-parent relation on cycle indices: cycle `p` is the bud-parent of cycle `c` when the
bridge source `(L[c.1]).2` belongs to the bud cycle of `p`. -/
def CactusBudParent [Fintype V] [DecidableEq V] {pred : V → Option V}
    (σ : Equiv.Perm {u : V // ¬ InStem pred u})
    (L : List ({u : V // ¬ InStem pred u} × V)) (p c : Fin L.length) : Prop :=
  (L[c.1]).2 ∈ cactusBudCycle σ (L[p.1]).1

/-- Definitional unfolding of `CactusBudParent`. -/
theorem cactusBudParent_def [Fintype V] [DecidableEq V] {pred : V → Option V}
    (σ : Equiv.Perm {u : V // ¬ InStem pred u})
    (L : List ({u : V // ¬ InStem pred u} × V)) (p c : Fin L.length) :
    CactusBudParent σ L p c = ((L[c.1]).2 ∈ cactusBudCycle σ (L[p.1]).1) := by
  unfold CactusBudParent; rfl

/-- Every bud-parent edge `CactusBudParent σ L p c` strictly increases the list index (`p < c`). -/
theorem cactusBudParent_lt [Fintype V] [DecidableEq V] {pred : V → Option V}
    {σ : Equiv.Perm {u : V // ¬ InStem pred u}}
    {L : List ({u : V // ¬ InStem pred u} × V)}
    (hinv : ∀ i : Fin L.length,
      Disjoint (cactusBudCycle σ (L[i.1]).1) (cactusReached σ (L.take i.1)) ∧
      (L[i.1]).2 ∈ cactusReached σ (L.take i.1))
    {p c : Fin L.length} (hbp : CactusBudParent σ L p c) : p < c := by
  by_contra hnot
  have hle : c.1 ≤ p.1 := by omega
  have hreach_c : (L[c.1]).2 ∈ cactusReached σ (L.take c.1) := (hinv c).2
  have hsub : cactusReached σ (L.take c.1) ⊆ cactusReached σ (L.take p.1) := by
    intro x hx
    rw [cactusReached_def] at hx ⊢
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · exact Finset.mem_union_left _ hx1
    · rcases Finset.mem_biUnion.mp hx2 with ⟨q, hq, hxq⟩
      have hq_take : q ∈ (L.take p.1).toFinset := by
        rw [List.mem_toFinset, List.mem_take_iff_getElem] at hq ⊢
        obtain ⟨idx, hidx, rfl⟩ := hq
        exact ⟨idx, by omega, rfl⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hq_take, hxq⟩)
  rw [cactusBudParent_def] at hbp
  exact Finset.disjoint_left.mp (hinv p).1 hbp (hsub hreach_c)

/-- Bud-ancestry chains are monotone with respect to list index order (`a ≤ b`). -/
theorem cactusBudAnc_le [Fintype V] [DecidableEq V] {pred : V → Option V}
    {σ : Equiv.Perm {u : V // ¬ InStem pred u}}
    {L : List ({u : V // ¬ InStem pred u} × V)}
    (hbp_lt : ∀ {p c : Fin L.length}, CactusBudParent σ L p c → p < c)
    {a b : Fin L.length} (hab : Relation.ReflTransGen (CactusBudParent σ L) a b) : a ≤ b := by
  induction hab with
  | refl => exact le_rfl
  | tail _ hbc ih => exact le_trans ih (le_of_lt (hbp_lt hbc))

/-- Any two bud-ancestors `a` and `b` of a common cycle `z` are comparable under bud-ancestry
when each cycle has at most one bud-parent. -/
theorem cactusBudAnc_linear [Fintype V] [DecidableEq V] {pred : V → Option V}
    {σ : Equiv.Perm {u : V // ¬ InStem pred u}}
    {L : List ({u : V // ¬ InStem pred u} × V)}
    (hbp_uniq : ∀ {p₁ p₂ c : Fin L.length},
      CactusBudParent σ L p₁ c → CactusBudParent σ L p₂ c → p₁ = p₂)
    {a b z : Fin L.length}
    (haz : Relation.ReflTransGen (CactusBudParent σ L) a z)
    (hbz : Relation.ReflTransGen (CactusBudParent σ L) b z) :
    Relation.ReflTransGen (CactusBudParent σ L) a b ∨
      Relation.ReflTransGen (CactusBudParent σ L) b a := by
  induction hbz generalizing a with
  | refl => exact Or.inl haz
  | @tail d c hbd hdc ih =>
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp haz with rfl | htr_a
    · exact Or.inr (hbd.tail hdc)
    · obtain ⟨d', had', hd'c⟩ := Relation.TransGen.tail'_iff.mp htr_a
      have hd_eq : d' = d := hbp_uniq hd'c hdc
      subst hd_eq
      exact ih had'

/-- Every bud cycle `t` that is not a bud-ancestor of `tmax` has zero eigenvector components. -/
theorem cactusBud_not_anc_zero [Fintype V] [DecidableEq V] {pred : V → Option V}
    {σ : Equiv.Perm {u : V // ¬ InStem pred u}}
    {L : List ({u : V // ¬ InStem pred u} × V)} {lam : ℂ} {w : V → ℂ}
    (hstep : ∀ (t : Fin L.length) (k : ℕ),
      algebraMap ℝ ℂ (cactusCycleWeight (Fintype.card V) t.1) * w (((σ ^ k) (L[t.1]).1).1) +
      (∑ t' : Fin L.length,
        if (((σ ^ (k + 1)) (L[t.1]).1).1) = (L[t'.1]).2 then w ((L[t'.1]).1).1 else 0) =
      lam * w (((σ ^ (k + 1)) (L[t.1]).1).1))
    (hlam_ne : lam ≠ 0) (tmax : Fin L.length)
    (hw_gt_tmax : ∀ t : Fin L.length, tmax < t → ∀ y ∈ cactusBudCycle σ (L[t.1]).1, w y = 0)
    (hnorm_ne_of_ne : ∀ t : Fin L.length, t ≠ tmax →
      ‖lam‖ ≠ cactusCycleWeight (Fintype.card V) t.1)
    (hbp_lt : ∀ {p c : Fin L.length}, CactusBudParent σ L p c → p < c)
    (d : ℕ) (t : Fin L.length) (hd : L.length - t.1 ≤ d)
    (hnot : ¬ Relation.ReflTransGen (CactusBudParent σ L) t tmax) :
    ∀ y ∈ cactusBudCycle σ (L[t.1]).1, w y = 0 := by
  induction d generalizing t with
  | zero => omega
  | succ d ih =>
    intro y hy
    by_cases hgt : tmax < t
    · exact hw_gt_tmax t hgt y hy
    · have hne_t : t ≠ tmax := fun h ↦ hnot (h ▸ .refl)
      refine cactusCycle_zero_of_bridge_zero hstep hlam_ne t (hnorm_ne_of_ne t hne_t) ?_ y hy
      intro z hz
      apply Finset.sum_eq_zero
      intro s _
      split_ifs with hzs
      · have hbp_ts : CactusBudParent σ L t s := by
          rw [cactusBudParent_def, ← hzs]; exact hz
        have hts_lt : t < s := hbp_lt hbp_ts
        have hnot_s : ¬ Relation.ReflTransGen (CactusBudParent σ L) s tmax :=
          fun hs ↦ hnot (Relation.ReflTransGen.head hbp_ts hs)
        exact ih s (by omega) hnot_s _ (cactusBudCycle_self_mem σ (L[s.1]).1)
      · rfl

/-- Every bud-ancestor `t` of `tmax` has a nonzero eigenvector component at its base bud vertex
`((L[t.1]).1).1`. -/
theorem cactusBud_anc_ne_zero [Fintype V] [DecidableEq V] {pred : V → Option V}
    {σ : Equiv.Perm {u : V // ¬ InStem pred u}}
    {L : List ({u : V // ¬ InStem pred u} × V)} {lam : ℂ} {w : V → ℂ}
    (hstep : ∀ (t : Fin L.length) (k : ℕ),
      algebraMap ℝ ℂ (cactusCycleWeight (Fintype.card V) t.1) * w (((σ ^ k) (L[t.1]).1).1) +
      (∑ t' : Fin L.length,
        if (((σ ^ (k + 1)) (L[t.1]).1).1) = (L[t'.1]).2 then w ((L[t'.1]).1).1 else 0) =
      lam * w (((σ ^ (k + 1)) (L[t.1]).1).1))
    (hlam_ne : lam ≠ 0) (tmax : Fin L.length)
    (hw_btmax_ne : w ((L[tmax.1]).1).1 ≠ 0)
    (hw_not_anc : ∀ t : Fin L.length,
      ¬ Relation.ReflTransGen (CactusBudParent σ L) t tmax →
      ∀ y ∈ cactusBudCycle σ (L[t.1]).1, w y = 0)
    (hbp_lt : ∀ {p c : Fin L.length}, CactusBudParent σ L p c → p < c)
    (hbp_uniq : ∀ {p₁ p₂ c : Fin L.length},
      CactusBudParent σ L p₁ c → CactusBudParent σ L p₂ c → p₁ = p₂)
    (d : ℕ) (t : Fin L.length) (hd : L.length - t.1 ≤ d)
    (hanc : Relation.ReflTransGen (CactusBudParent σ L) t tmax) :
    w ((L[t.1]).1).1 ≠ 0 := by
  have hcw_pos : ∀ s : ℕ, 0 < cactusCycleWeight (Fintype.card V) s := by
    intro s; rw [cactusCycleWeight_def]; positivity
  induction d generalizing t with
  | zero => omega
  | succ d ih =>
    by_cases heq_t : t = tmax
    · subst heq_t; exact hw_btmax_ne
    · obtain ⟨t₁, hbp_t1, hanc_t1⟩ :
          ∃ t₁ : Fin L.length,
            CactusBudParent σ L t t₁ ∧ Relation.ReflTransGen (CactusBudParent σ L) t₁ tmax := by
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp hanc with h1 | htr
        · exact (heq_t h1.symm).elim
        · exact Relation.TransGen.head'_iff.mp htr
      have ht1_gt : t < t₁ := hbp_lt hbp_t1
      have hwt1_ne : w ((L[t₁.1]).1).1 ≠ 0 := ih t₁ (by omega) hanc_t1
      have ht1_uniq : ∀ s : Fin L.length,
          CactusBudParent σ L t s → Relation.ReflTransGen (CactusBudParent σ L) s tmax →
          s = t₁ := by
        intro s hbps hancs
        by_contra hne_s
        rcases cactusBudAnc_linear hbp_uniq hanc_t1 hancs with h1s | hs1
        · rcases Relation.reflTransGen_iff_eq_or_transGen.mp h1s with rfl | htr
          · exact hne_s rfl
          · obtain ⟨p, h1p, hps⟩ := Relation.TransGen.tail'_iff.mp htr
            have hpt : p = t := hbp_uniq hps hbps
            subst hpt
            exact absurd (cactusBudAnc_le hbp_lt h1p) (not_le_of_gt ht1_gt)
        · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hs1 with rfl | htr
          · exact hne_s rfl
          · obtain ⟨p, hsp, hp1⟩ := Relation.TransGen.tail'_iff.mp htr
            have hpt : p = t := hbp_uniq hp1 hbp_t1
            subst p
            have hst_gt : t < s := hbp_lt hbps
            exact absurd (cactusBudAnc_le hbp_lt hsp) (not_le_of_gt hst_gt)
      let p := cactusBudPeriod σ (L[t.1]).1
      let c := algebraMap ℝ ℂ (cactusCycleWeight (Fintype.card V) t.1)
      have hp_pos : 0 < p := cactusBudPeriod_pos σ (L[t.1]).1
      have htel := cactusCycle_telescoping hstep t
      dsimp only at htel
      have hmem_t1 : (L[t₁.1]).2 ∈ cactusBudCycle σ (L[t.1]).1 := by
        rw [← cactusBudParent_def]; exact hbp_t1
      rw [cactusBudCycle_def] at hmem_t1
      obtain ⟨j, hj_lt, hj_eq⟩ := Finset.mem_image.mp hmem_t1
      rw [Finset.mem_range] at hj_lt
      let k₀ : ℕ := (j + p - 1) % p
      have hk₀_lt : k₀ < p := Nat.mod_lt _ hp_pos
      have hk₀_eq : (((σ ^ (k₀ + 1)) (L[t.1]).1).1) = (L[t₁.1]).2 := by
        have hmod : (k₀ + 1) % p = j := by
          dsimp only [k₀]
          rw [Nat.mod_add_mod]
          have : j + p - 1 + 1 = j + p := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
        have hpow : (σ ^ (k₀ + 1)) (L[t.1]).1 = (σ ^ j) (L[t.1]).1 := by
          conv_lhs => rw [← Nat.mod_add_div (k₀ + 1) p, hmod, pow_add,
            Equiv.Perm.mul_apply, pow_mul, cactusBudPeriod_pow_mul_eq σ (L[t.1]).1 ((k₀ + 1) / p)]
        exact (congrArg Subtype.val hpow).trans hj_eq
      have hsum_collapse :
          (∑ k ∈ Finset.range p, c ^ (p - 1 - k) * lam ^ k *
            (∑ s : Fin L.length,
              if (((σ ^ (k + 1)) (L[t.1]).1).1) = (L[s.1]).2 then w ((L[s.1]).1).1 else 0)) =
          c ^ (p - 1 - k₀) * lam ^ k₀ * w ((L[t₁.1]).1).1 := by
        rw [Finset.sum_eq_single k₀]
        · rw [hk₀_eq]
          have hinner :
              (∑ s : Fin L.length,
                if (L[t₁.1]).2 = (L[s.1]).2 then w ((L[s.1]).1).1 else 0) =
              w ((L[t₁.1]).1).1 := by
            rw [Finset.sum_eq_single t₁]
            · simp
            · intro s _ hst1
              split_ifs with h12
              · have hbps : CactusBudParent σ L t s := by
                  rw [cactusBudParent_def, ← h12, ← cactusBudParent_def]; exact hbp_t1
                by_cases hancs : Relation.ReflTransGen (CactusBudParent σ L) s tmax
                · exact (hst1 (ht1_uniq s hbps hancs)).elim
                · exact hw_not_anc s hancs _ (cactusBudCycle_self_mem σ (L[s.1]).1)
              · rfl
            · intro h; exact (h (Finset.mem_univ t₁)).elim
          rw [hinner]
        · intro k hk hkk₀
          rw [Finset.mem_range] at hk
          have hinner0 :
              (∑ s : Fin L.length,
                if (((σ ^ (k + 1)) (L[t.1]).1).1) = (L[s.1]).2 then
                  w ((L[s.1]).1).1
                else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro s _
            split_ifs with hks
            · have hbps : CactusBudParent σ L t s := by
                rw [cactusBudParent_def, ← hks]
                exact cactusBudCycle_pow_mem σ (L[t.1]).1 (k + 1)
              by_cases hancs : Relation.ReflTransGen (CactusBudParent σ L) s tmax
              · have hst1 := ht1_uniq s hbps hancs
                subst hst1
                exfalso
                apply hkk₀
                have hmod1 : (k + 1) % p = j := by
                  have hpow1 : ((σ ^ ((k + 1) % p)) (L[t.1]).1).1 = ((σ ^ j) (L[t.1]).1).1 := by
                    have hm : (σ ^ ((k + 1) % p)) (L[t.1]).1 = (σ ^ (k + 1)) (L[t.1]).1 := by
                      conv_rhs => rw [← Nat.mod_add_div (k + 1) p, pow_add,
                        Equiv.Perm.mul_apply, pow_mul,
                        cactusBudPeriod_pow_mul_eq σ (L[t.1]).1 ((k + 1) / p)]
                    exact (congrArg Subtype.val hm).trans (hks.trans hj_eq.symm)
                  exact cactusBudPeriod_pow_inj σ (L[t.1]).1 (Nat.mod_lt _ hp_pos) hj_lt hpow1
                have hmod2 : (k₀ + 1) % p = j := by
                  dsimp only [k₀]
                  rw [Nat.mod_add_mod]
                  have : j + p - 1 + 1 = j + p := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
                have hmod_k : k % p = k₀ % p := by
                  have h1 : (k + 1) % p = (k₀ + 1) % p := hmod1.trans hmod2.symm
                  have h2 := congrArg (fun x ↦ (x + (p - 1)) % p) h1
                  rw [Nat.mod_add_mod, Nat.mod_add_mod] at h2
                  have he1 : k + 1 + (p - 1) = k + p := by omega
                  have he2 : k₀ + 1 + (p - 1) = k₀ + p := by omega
                  rw [he1, he2, Nat.add_mod_right, Nat.add_mod_right] at h2
                  exact h2
                rwa [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk₀_lt] at hmod_k
              · exact hw_not_anc s hancs _ (cactusBudCycle_self_mem σ (L[s.1]).1)
            · rfl
          rw [hinner0, mul_zero]
        · intro h; exact (h (Finset.mem_range.mpr hk₀_lt)).elim
      rw [hsum_collapse] at htel
      intro hbt0
      rw [hbt0, mul_zero] at htel
      have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (hcw_pos t.1).ne'
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc_ne) (pow_ne_zero _ hlam_ne))
        hwt1_ne htel.symm

end CactusBudSeparation

end Papers.arxiv_2104_01850
