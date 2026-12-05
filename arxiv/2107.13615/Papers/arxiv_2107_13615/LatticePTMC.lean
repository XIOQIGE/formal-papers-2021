module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Italo J. Dejter, Luis R. Fuentes, Carlos A.
   Martinez, "Multilattice graphs and perfect domination", arXiv:2107.13615,
   https://arxiv.org/abs/2107.13615. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_13615.Basic

import Mathlib.Algebra.Group.Fin.Basic

/-!
# Lattice, Periodic, and Multiplicity Theory of PTMCs in $\Lambda_n$

Formalization of the ball-cardinality comparison (`Remark` in Section 1), periodicity and
fundamental-region multiplicity theory (`Subsections 1.1–1.2`), and shared component-decomposition
and box-projection infrastructure from Dejter, Fuentes, and Araujo / Martinez (`arXiv:2107.13615`,
`dm051022.tex`) in Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_13615.card_truncBallFinset_lt_card_intL1Ball`,
  `Papers.arxiv_2107_13615.natCard_truncSphere_lt_card_intL1Ball`
- `Papers.arxiv_2107_13615.IsTPTMCWith`, `Papers.arxiv_2107_13615.IsPeriodic`,
  `Papers.arxiv_2107_13615.IsLatticeTPTMC.isPeriodic`,
  `Papers.arxiv_2107_13615.le_period_of_isTPTMCWith_periodic`,
  `Papers.arxiv_2107_13615.exists_box_of_isTPTMCWith`,
  `Papers.arxiv_2107_13615.three_le_period_of_isTPTMCWith_periodic`,
  `Papers.arxiv_2107_13615.three_le_mul_period_of_isTPTMCWith_periodic`,
  `Papers.arxiv_2107_13615.t_le_dim_of_isTPTMCWith_periodic`
- `Papers.arxiv_2107_13615.HasTPTMCTiling`,
  `Papers.arxiv_2107_13615.IsTPTMCWithMultiplicity`,
  `Papers.arxiv_2107_13615.IsLatticeTPTMCWithMultiplicity`,
  `Papers.arxiv_2107_13615.IsLatticeTPTMC.isLatticeTPTMCWithMultiplicity`,
  `Papers.arxiv_2107_13615.IsLatticeTwoRadiiPTMC`,
  `Papers.arxiv_2107_13615.isTwoRadiiPTMC_one_one_imp_isPDS`
- `Papers.arxiv_2107_13615.pieceComp`, `Papers.arxiv_2107_13615.inducedCompVerts_pieceComp`,
  `Papers.arxiv_2107_13615.pieceComp_surjective`,
  `Papers.arxiv_2107_13615.pieceComp_injective`, `Papers.arxiv_2107_13615.boxClosest_le`
-/

@[expose] public section

namespace Papers.arxiv_2107_13615

/-! ### 1. Singleton Ball Strict Inequality vs. $\ell_1$ Balls -/

section BallCardinalityCompare

/-- For $1 < t \le n$, `truncBallFinset v t` has strictly smaller cardinality than the $\ell_1$
closed ball `Combinatorics.Grid.intL1Ball v t`, witnessed by $v + 2 e_0$. -/
theorem card_truncBallFinset_lt_card_intL1Ball {n t : ℕ} (ht1 : 1 < t) (htn : t ≤ n)
    (v : Fin n → ℤ) :
    (truncBallFinset v t).card < (Combinatorics.Grid.intL1Ball v t).card := by
  have hsub : truncBallFinset v t ⊆ Combinatorics.Grid.intL1Ball v t := fun u hu ↦ by
    rw [Combinatorics.Grid.mem_intL1Ball, Combinatorics.Grid.intL1Dist_comm]
    exact ((truncDist_le_iff_of_le htn u v).mp (mem_truncBallFinset.mp hu).2).2
  let i₀ : Fin n := ⟨0, by omega⟩; let w := v + Combinatorics.Grid.intAxisPoint n i₀ 2
  have hw_in : w ∈ Combinatorics.Grid.intL1Ball v t := by
    rw [Combinatorics.Grid.mem_intL1Ball, Combinatorics.Grid.intL1Dist_def,
      show v - w = -Combinatorics.Grid.intAxisPoint n i₀ 2 by simp [w],
      Combinatorics.Grid.intL1Norm_neg, Combinatorics.Grid.intL1Norm_intAxisPoint]; omega
  have hw_not : w ∉ truncBallFinset v t := fun hw ↦ by
    have hinf := (mem_truncBallFinset.mp hw).1
    rw [Combinatorics.Grid.intLInfDist_def,
      show v - w = -Combinatorics.Grid.intAxisPoint n i₀ 2 by simp [w],
      Combinatorics.Grid.intLInfNorm_neg, Combinatorics.Grid.intLInfNorm_intAxisPoint] at hinf
    omega
  exact Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq ↦ hw_not (hEq ▸ hw_in)⟩)

/-- For $1 < t \le n$, the singleton truncated $t$-sphere has strictly smaller `Nat.card` than the
corresponding $\ell_1$ closed ball `Combinatorics.Grid.intL1Ball v t`. -/
theorem natCard_truncSphere_lt_card_intL1Ball {n t : ℕ} (ht1 : 1 < t) (htn : t ≤ n)
    (v : Fin n → ℤ) :
    Nat.card (truncSphere ({v} : Set (Fin n → ℤ)) t) <
      (Combinatorics.Grid.intL1Ball v t).card := by
  rw [← coe_truncBallFinset_of_le htn v, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  exact card_truncBallFinset_lt_card_intL1Ball ht1 htn v

end BallCardinalityCompare

/-! ### 2. Predicates, Periodicity, and Multiplicity -/

section PeriodicityAndMultiplicity

/-- A subset $S \subseteq \mathbb{Z}^n$ is a $t$-PTMC$[H]$ if it is a $t$-PTMC in $\Lambda_n$,
$H$ is finite, and every connected component of $[S]$ is a translate of $H$. -/
def IsTPTMCWith (n t : ℕ) (H S : Set (Fin n → ℤ)) : Prop :=
  IsTPTMC n t S ∧ H.Finite ∧ ∀ C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
    ∃ z : Fin n → ℤ, inducedCompVerts S C = (· + z) '' H

lemma isTPTMCWith_def (n t : ℕ) (H S : Set (Fin n → ℤ)) :
    IsTPTMCWith n t H S = (IsTPTMC n t S ∧ H.Finite ∧
      ∀ C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
        ∃ z : Fin n → ℤ, inducedCompVerts S C = (· + z) '' H) := rfl

@[simp, grind =] lemma isTPTMCWith_iff (n t : ℕ) (H S : Set (Fin n → ℤ)) :
    IsTPTMCWith n t H S ↔ IsTPTMC n t S ∧ H.Finite ∧
      ∀ C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
        ∃ z : Fin n → ℤ, inducedCompVerts S C = (· + z) '' H := Iff.rfl

/-- Underlying `IsTPTMC` property of an `IsTPTMCWith` code. -/
lemma IsTPTMCWith.isTPTMC {n t : ℕ} {H S : Set (Fin n → ℤ)} (h : IsTPTMCWith n t H S) :
    IsTPTMC n t S := h.1

/-- An `IsLatticeTPTMC` satisfies `IsTPTMCWith`. -/
lemma IsLatticeTPTMC.isTPTMCWith {n t : ℕ} {H S : Set (Fin n → ℤ)}
    (h : IsLatticeTPTMC n t H S) : IsTPTMCWith n t H S := ⟨h.1, h.2.1, h.2.2.1⟩

/-- A subset $S \subseteq \mathbb{Z}^n$ is `p`-periodic if every $p_i > 0$ and $S$ is invariant
under $\pm p_i e_i$ in every coordinate direction $i$. -/
def IsPeriodic (n : ℕ) (p : Fin n → ℕ) (S : Set (Fin n → ℤ)) : Prop :=
  (∀ i : Fin n, 0 < p i) ∧ ∀ v ∈ S, ∀ i : Fin n,
    v + Combinatorics.Grid.intAxisPoint n i (p i : ℤ) ∈ S ∧
    v - Combinatorics.Grid.intAxisPoint n i (p i : ℤ) ∈ S

lemma isPeriodic_def (n : ℕ) (p : Fin n → ℕ) (S : Set (Fin n → ℤ)) :
    IsPeriodic n p S = ((∀ i : Fin n, 0 < p i) ∧ ∀ v ∈ S, ∀ i : Fin n,
      v + Combinatorics.Grid.intAxisPoint n i (p i : ℤ) ∈ S ∧
      v - Combinatorics.Grid.intAxisPoint n i (p i : ℤ) ∈ S) := rfl

lemma isPeriodic_iff (n : ℕ) (p : Fin n → ℕ) (S : Set (Fin n → ℤ)) :
    IsPeriodic n p S ↔ (∀ i : Fin n, 0 < p i) ∧ ∀ v ∈ S, ∀ i : Fin n,
      v + Combinatorics.Grid.intAxisPoint n i (p i : ℤ) ∈ S ∧
      v - Combinatorics.Grid.intAxisPoint n i (p i : ℤ) ∈ S := Iff.rfl

/-- Translation invariance on a finite nonempty subset of $\mathbb{Z}^n$: equal translate images
force equal shift vectors. -/
lemma eq_of_add_image_eq {n : ℕ} {A : Set (Fin n → ℤ)} (hfin : A.Finite)
    (hne : A.Nonempty) {z₁ z₂ : Fin n → ℤ} (hEq : (· + z₁) '' A = (· + z₂) '' A) : z₁ = z₂ := by
  by_contra hne_z; obtain ⟨x₀, hx₀⟩ := hne
  have hstep : ∀ w ∈ A, w + (z₁ - z₂) ∈ A := fun w hw ↦ by
    obtain ⟨w', hw', hw'Eq⟩ := hEq ▸ Set.mem_image_of_mem (· + z₁) hw
    exact (show w + (z₁ - z₂) = w' from funext fun i ↦ by
      have := congr_fun hw'Eq i; simp only [Pi.add_apply] at this; simp; omega) ▸ hw'
  have hiter : ∀ k : ℕ, x₀ + (k : ℤ) • (z₁ - z₂) ∈ A := fun k ↦ by
    induction k with
    | zero => simpa using hx₀
    | succ k ih =>
      rw [show x₀ + ((k + 1 : ℕ) : ℤ) • (z₁ - z₂) = x₀ + (k : ℤ) • (z₁ - z₂) + (z₁ - z₂) from
        funext fun i ↦ by simp; ring]
      exact hstep _ ih
  have hinj : Function.Injective fun k : ℕ ↦ x₀ + (k : ℤ) • (z₁ - z₂) := fun k₁ k₂ hEqk ↦ by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (sub_ne_zero.mpr hne_z)
    have hki := congr_fun hEqk i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hki
    have hkeq : (k₁ : ℤ) = (k₂ : ℤ) := mul_right_cancel₀ hi (by simpa using add_left_cancel hki)
    omega
  exact (Set.infinite_range_of_injective hinj).mono (Set.range_subset_iff.mpr hiter) hfin

/-- Shifting by any integer multiple of $p_i e_i$ preserves a `p`-periodic set `S`. -/
lemma IsPeriodic.add_int_intAxisPoint_mem {n : ℕ} {p : Fin n → ℕ} {S : Set (Fin n → ℤ)}
    (hp : IsPeriodic n p S) {v : Fin n → ℤ} (hv : v ∈ S) (i : Fin n) (k : ℤ) :
    v + Combinatorics.Grid.intAxisPoint n i (k * p i) ∈ S := by
  have hnat : ∀ sgn : ℤ, (∀ w ∈ S, w + Combinatorics.Grid.intAxisPoint n i (sgn * p i) ∈ S) →
      ∀ m : ℕ, v + Combinatorics.Grid.intAxisPoint n i ((m : ℤ) * (sgn * p i)) ∈ S := by
    intro sgn hsgn m; induction m with
    | zero => simpa using hv
    | succ m ih =>
      have hEq : v + Combinatorics.Grid.intAxisPoint n i ((m : ℤ) * (sgn * p i)) +
          Combinatorics.Grid.intAxisPoint n i (sgn * p i) =
          v + Combinatorics.Grid.intAxisPoint n i (((m + 1 : ℕ) : ℤ) * (sgn * p i)) := by
        ext j; by_cases hj : j = i
        · subst hj; simp; ring
        · simp [hj]
      exact hEq ▸ hsgn _ ih
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · simpa using hnat 1 (fun w hw ↦ by simpa using (hp.2 w hw i).1) m
  · rw [show v + Combinatorics.Grid.intAxisPoint n i (-(m : ℤ) * p i) =
        v + Combinatorics.Grid.intAxisPoint n i ((m : ℤ) * (-1 * p i)) from by
      ext j; by_cases hj : j = i
      · subst hj; simp
      · simp [hj]]
    exact hnat (-1) (fun w hw ↦ by simpa [sub_eq_add_neg] using (hp.2 w hw i).2) m

/-- Shifting by any period vector `fun i ↦ q i * p i` preserves a `p`-periodic set `S`. -/
lemma IsPeriodic.add_mul_period_mem {n : ℕ} {p : Fin n → ℕ} {S : Set (Fin n → ℤ)}
    (hp : IsPeriodic n p S) {v : Fin n → ℤ} (hv : v ∈ S) (q : Fin n → ℤ) :
    v + (fun i ↦ q i * (p i : ℤ)) ∈ S := by
  have hsum : ∀ s : Finset (Fin n),
      v + ∑ i ∈ s, Combinatorics.Grid.intAxisPoint n i (q i * p i) ∈ S := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using hv
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, add_comm (Combinatorics.Grid.intAxisPoint n i _), ← add_assoc]
      exact hp.add_int_intAxisPoint_mem ih i (q i)
  rw [show (fun i ↦ q i * (p i : ℤ)) =
      ∑ i : Fin n, Combinatorics.Grid.intAxisPoint n i (q i * p i) from by
    ext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))]
  exact hsum Finset.univ

/-- Every lattice $t$-PTMC$[H]$ in $\Lambda_n$ is periodic. -/
theorem IsLatticeTPTMC.isPeriodic {n t : ℕ} {H S : Set (Fin n → ℤ)}
    (h : IsLatticeTPTMC n t H S) : ∃ p : Fin n → ℕ, IsPeriodic n p S := by
  rcases h with ⟨-, -, -, L, C₀, hL, hC_all, hz_all⟩; have := hL
  have hperiod : ∀ i : Fin n, ∃ m : ℕ, 0 < m ∧ Combinatorics.Grid.intAxisPoint n i (m : ℤ) ∈ L :=
    fun i ↦ by
      obtain ⟨a, b, hne, hEq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦
        (QuotientAddGroup.mk (Combinatorics.Grid.intAxisPoint n i (k : ℤ)) : (Fin n → ℤ) ⧸ L))
      have hsub : ∀ x y : ℕ, x < y →
          QuotientAddGroup.mk (Combinatorics.Grid.intAxisPoint n i (x : ℤ)) =
            QuotientAddGroup.mk (Combinatorics.Grid.intAxisPoint n i (y : ℤ)) →
          Combinatorics.Grid.intAxisPoint n i ((y - x : ℕ) : ℤ) ∈ L := fun x y hxy hq ↦ by
        have hmem : Combinatorics.Grid.intAxisPoint n i (y : ℤ) -
            Combinatorics.Grid.intAxisPoint n i (x : ℤ) ∈ L := by
          rw [sub_eq_neg_add]; exact QuotientAddGroup.eq.mp hq
        rwa [show Combinatorics.Grid.intAxisPoint n i ((y - x : ℕ) : ℤ) =
            Combinatorics.Grid.intAxisPoint n i (y : ℤ) -
              Combinatorics.Grid.intAxisPoint n i (x : ℤ) from by
          ext j; by_cases hj : j = i <;> simp [hj, Nat.cast_sub hxy.le]]
      rcases lt_or_gt_of_ne hne with hab | hba
      · exact ⟨b - a, Nat.sub_pos_of_lt hab, hsub a b hab hEq⟩
      · exact ⟨a - b, Nat.sub_pos_of_lt hba, hsub b a hba hEq.symm⟩
  choose p hp_pos hp_mem using hperiod
  refine ⟨p, hp_pos, fun v hv i ↦ ?_⟩
  obtain ⟨C, hvC⟩ := Set.mem_iUnion.mp ((iUnion_inducedCompVerts S).symm ▸ hv)
  obtain ⟨z, hzL, hCz⟩ := hC_all C
  have hshift : ∀ w ∈ L, v + w ∈ S := fun w hwL ↦ by
    obtain ⟨Cw, hCw⟩ := hz_all (z + w) (L.add_mem hzL hwL)
    obtain ⟨x, hxC₀, rfl⟩ := hCz ▸ hvC
    exact inducedCompVerts_subset S Cw (hCw ▸ ⟨x, hxC₀, funext fun j ↦ by simp; ring⟩)
  exact ⟨hshift _ (hp_mem i), by simpa [sub_eq_add_neg] using hshift _ (L.neg_mem (hp_mem i))⟩

/-- For any periodic $t$-PTMC$[H]$ whose component `C` is the coordinate box
$\prod_i [a_i, b_i]$, the period $p_i$ in every direction satisfies $(b_i - a_i) + 3 \le p_i$. -/
theorem le_period_of_isTPTMCWith_periodic {n t : ℕ} {H S : Set (Fin n → ℤ)} {p : Fin n → ℕ}
    (hS : IsTPTMCWith n t H S) (hp : IsPeriodic n p S)
    (C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent) {a b : Fin n → ℤ}
    (hC : inducedCompVerts S C = Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i))
    (i : Fin n) : (b i - a i).natAbs + 3 ≤ p i := by
  obtain ⟨v₀, hv₀⟩ := inducedCompVerts_nonempty (G := SimpleGraph.intLatticeGraph n) S C
  rw [hC] at hv₀
  have hab : ∀ j, a j ≤ b j := fun j ↦ (hv₀ j (Set.mem_univ j)).1.trans (hv₀ j (Set.mem_univ j)).2
  have haC : a ∈ inducedCompVerts S C := hC ▸ fun j _ ↦ ⟨le_rfl, hab j⟩
  have hbC : b ∈ inducedCompVerts S C := hC ▸ fun j _ ↦ ⟨hab j, le_rfl⟩
  let e := Combinatorics.Grid.intAxisPoint n i (p i : ℤ)
  have haeS := (hp.2 a (inducedCompVerts_subset S C haC) i).1
  by_contra hlt; have hbi := hab i; have hp_pos := hp.1 i
  have hple : (p i : ℤ) ≤ b i - a i + 2 := by omega
  let u : Fin n → ℤ := Function.update a i (b i)
  have huC : u ∈ inducedCompVerts S C := hC ▸ fun j _ ↦ by
    by_cases hj : j = i
    · subst hj; simp [u, hbi]
    · simp [u, hj, hab j]
  have huS := inducedCompVerts_subset S C huC
  rcases le_or_gt (p i : ℤ) (b i - a i) with hle0 | hgt0
  · have haeC : a + e ∈ inducedCompVerts S C := hC ▸ fun j _ ↦ by
      by_cases hj : j = i
      · subst hj; simp [e]; omega
      · simp [e, hj, hab j]
    obtain ⟨_, haComp⟩ := mem_inducedCompVerts.mp haC
    obtain ⟨_, hbComp⟩ := mem_inducedCompVerts.mp hbC
    obtain ⟨wk⟩ := SimpleGraph.ConnectedComponent.exact (haComp.trans hbComp.symm)
    have hwalk : ∀ {x y : { z : Fin n → ℤ // z ∈ S }},
        ((SimpleGraph.intLatticeGraph n).induce S).Walk x y →
        ∃ (hx' : x.1 + e ∈ S) (hy' : y.1 + e ∈ S),
          ((SimpleGraph.intLatticeGraph n).induce S).Reachable ⟨x.1 + e, hx'⟩ ⟨y.1 + e, hy'⟩ := by
      intro x y q; induction q with
      | @nil u₀ => exact ⟨(hp.2 u₀.1 u₀.2 i).1, (hp.2 u₀.1 u₀.2 i).1, SimpleGraph.Reachable.refl _⟩
      | @cons x z y hadj q ih =>
        obtain ⟨hzS, hyS, hr⟩ := ih; have hxS := (hp.2 x.1 x.2 i).1
        have hadj' : ((SimpleGraph.intLatticeGraph n).induce S).Adj
            ⟨x.1 + e, hxS⟩ ⟨z.1 + e, hzS⟩ := by
          change (SimpleGraph.intLatticeGraph n).Adj (x.1 + e) (z.1 + e)
          rw [SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one,
            Combinatorics.Grid.intL1Dist_add_right]
          exact SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one.mp hadj
        exact ⟨hxS, hyS, (SimpleGraph.Adj.reachable hadj').trans hr⟩
    obtain ⟨_, hbeS', hr⟩ := hwalk wk; obtain ⟨_, haeComp⟩ := mem_inducedCompVerts.mp haeC
    have hbeC : b + e ∈ inducedCompVerts S C :=
      mem_inducedCompVerts.mpr ⟨hbeS', (SimpleGraph.ConnectedComponent.sound hr.symm).trans haeComp⟩
    have hbei := ((hC ▸ hbeC) i (Set.mem_univ i)).2
    simp only [Pi.add_apply, e, Combinatorics.Grid.intAxisPoint_apply_self] at hbei; omega
  · by_cases heq1 : (p i : ℤ) = b i - a i + 1
    · have hadj : (SimpleGraph.intLatticeGraph n).Adj u (a + e) :=
        SimpleGraph.intLatticeGraph_adj_iff_exists_unique_coord.mpr
          ⟨i, fun j hj ↦ by simp [u, e, hj], by
            simp only [u, Function.update_self, Pi.add_apply, e,
              Combinatorics.Grid.intAxisPoint_apply_self, heq1]
            rw [abs_of_neg (by omega)]; omega⟩
      obtain ⟨huS', huComp⟩ := mem_inducedCompVerts.mp huC
      have hadjS : ((SimpleGraph.intLatticeGraph n).induce S).Adj ⟨u, huS'⟩ ⟨a + e, haeS⟩ := hadj
      have haeC : a + e ∈ inducedCompVerts S C := mem_inducedCompVerts.mpr ⟨haeS,
        (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadjS).symm.trans huComp⟩
      have haei := ((hC ▸ haeC) i (Set.mem_univ i)).2
      simp only [Pi.add_apply, e, Combinatorics.Grid.intAxisPoint_apply_self] at haei; omega
    · have heq2 : (p i : ℤ) = b i - a i + 2 := by omega
      let w : Fin n → ℤ := Function.update a i (b i + 1)
      have hadj₁ : (SimpleGraph.intLatticeGraph n).Adj w u :=
        SimpleGraph.intLatticeGraph_adj_iff_exists_unique_coord.mpr
          ⟨i, fun j hj ↦ by simp [w, u, hj], by simp [w, u]⟩
      have hadj₂ : (SimpleGraph.intLatticeGraph n).Adj w (a + e) :=
        SimpleGraph.intLatticeGraph_adj_iff_exists_unique_coord.mpr
          ⟨i, fun j hj ↦ by simp [w, e, hj], by
            simp only [w, Function.update_self, Pi.add_apply, e,
              Combinatorics.Grid.intAxisPoint_apply_self, heq2]
            rw [abs_of_neg (by omega)]; omega⟩
      have hne : u ≠ a + e := fun hEq ↦ by
        have := congr_fun hEq i; simp [u, e, heq2] at this; omega
      have hwS := hS.isTPTMC.mem_of_adj_two huS haeS hne hadj₁ hadj₂
      obtain ⟨huS', huComp⟩ := mem_inducedCompVerts.mp huC
      have hadjS : ((SimpleGraph.intLatticeGraph n).induce S).Adj ⟨w, hwS⟩ ⟨u, huS'⟩ := hadj₁
      have hwC : w ∈ inducedCompVerts S C := mem_inducedCompVerts.mpr ⟨hwS,
        (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadjS).trans huComp⟩
      have hwi := ((hC ▸ hwC) i (Set.mem_univ i)).2
      simp only [w, Function.update_self] at hwi; omega

/-- Every connected component `C` of a $t$-PTMC$[H]$ is a coordinate box $\prod_i [a_i, b_i]$. -/
lemma exists_box_of_isTPTMCWith {n t : ℕ} {H S : Set (Fin n → ℤ)}
    (hS : IsTPTMCWith n t H S) (C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent) :
    ∃ a b : Fin n → ℤ, (∀ i, a i ≤ b i) ∧
      inducedCompVerts S C = Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i) := by
  obtain ⟨z, hz⟩ := hS.2.2 C; have hfin : (inducedCompVerts S C).Finite := hz ▸ hS.2.1.image _
  obtain ⟨hpi, hord⟩ := inducedCompVerts_eq_pi_interval hS.isTPTMC C
  let I : Fin n → Set ℤ := fun i ↦ { x | ∃ v ∈ inducedCompVerts S C, v i = x }
  have hIfin : ∀ i, (I i).Finite := fun i ↦
    (show I i = (fun v : Fin n → ℤ ↦ v i) '' inducedCompVerts S C from by ext x; simp [I]) ▸
      hfin.image _
  have hIne : ∀ i, (I i).Nonempty := fun i ↦
    let ⟨v₀, hv₀⟩ := inducedCompVerts_nonempty (G := SimpleGraph.intLatticeGraph n) S C
    ⟨v₀ i, v₀, hv₀, rfl⟩
  let a := fun i ↦ (hIfin i).toFinset.min' ((Set.Finite.toFinset_nonempty _).mpr (hIne i))
  let b := fun i ↦ (hIfin i).toFinset.max' ((Set.Finite.toFinset_nonempty _).mpr (hIne i))
  refine ⟨a, b, fun i ↦ Finset.min'_le _ _ (Finset.max'_mem _ _), ?_⟩
  rw [hpi]; ext v; simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
  exact forall_congr' fun i ↦
    ⟨fun hv ↦ ⟨Finset.min'_le _ _ ((hIfin i).mem_toFinset.mpr hv),
        Finset.le_max' _ _ ((hIfin i).mem_toFinset.mpr hv)⟩,
      fun hv ↦ (hord i).out ((hIfin i).mem_toFinset.mp (Finset.min'_mem _ _))
        ((hIfin i).mem_toFinset.mp (Finset.max'_mem _ _)) hv⟩

/-- In any periodic $t$-PTMC$[H]$, every coordinate period satisfies $3 \le p_i$. -/
theorem three_le_period_of_isTPTMCWith_periodic {n t : ℕ} {H S : Set (Fin n → ℤ)}
    {p : Fin n → ℕ} (hS : IsTPTMCWith n t H S) (hp : IsPeriodic n p S) (i : Fin n) : 3 ≤ p i := by
  obtain ⟨s, ⟨hsS, -⟩, -⟩ := hS.isTPTMC.existsUnique_closest 0
  obtain ⟨a, b, -, hC⟩ := exists_box_of_isTPTMCWith hS
    (((SimpleGraph.intLatticeGraph n).induce S).connectedComponentMk ⟨s, hsS⟩)
  exact Nat.le_trans (Nat.le_add_left 3 _) (le_period_of_isTPTMCWith_periodic hS hp _ hC i)

/-- In any periodic $t$-PTMC$[H]$, every positive multiple $k_i p_i$ satisfies $3 \le k_i p_i$. -/
theorem three_le_mul_period_of_isTPTMCWith_periodic {n t : ℕ} {H S : Set (Fin n → ℤ)}
    {p k : Fin n → ℕ} (hS : IsTPTMCWith n t H S) (hp : IsPeriodic n p S)
    (hk : ∀ i, 0 < k i) (i : Fin n) : 3 ≤ k i * p i := by
  have := three_le_period_of_isTPTMCWith_periodic hS hp i; have := hk i; nlinarith

/-- For any periodic $t$-PTMC$[H]$ in dimension $n \ge 1$, the radius satisfies $t \le n$. -/
theorem t_le_dim_of_isTPTMCWith_periodic {n t : ℕ} (hn : 0 < n) {H S : Set (Fin n → ℤ)}
    {p : Fin n → ℕ} (hS : IsTPTMCWith n t H S) (hp : IsPeriodic n p S) : t ≤ n := by
  obtain ⟨s, ⟨hsS, -⟩, -⟩ := hS.isTPTMC.existsUnique_closest 0
  let C₀ := ((SimpleGraph.intLatticeGraph n).induce S).connectedComponentMk ⟨s, hsS⟩
  obtain ⟨a, b, hab, hC₀⟩ := exists_box_of_isTPTMCWith hS C₀
  let i₀ : Fin n := ⟨0, hn⟩; let step := (b i₀ - a i₀).natAbs + 1
  let s₁ := s + Combinatorics.Grid.intAxisPoint n i₀ ((step : ℤ) * p i₀)
  have hs₁S := hp.add_int_intAxisPoint_mem hsS i₀ step
  let C₁ := ((SimpleGraph.intLatticeGraph n).induce S).connectedComponentMk ⟨s₁, hs₁S⟩
  have hsC₀ : s ∈ inducedCompVerts S C₀ := mem_inducedCompVerts.mpr ⟨hsS, rfl⟩
  have hs₁_not : s₁ ∉ inducedCompVerts S C₀ := fun hmem ↦ by
    have hsi := (hC₀ ▸ hsC₀) i₀ (Set.mem_univ i₀); have hs₁i := (hC₀ ▸ hmem) i₀ (Set.mem_univ i₀)
    have hp3z : (3 : ℤ) ≤ p i₀ := by
      have := three_le_period_of_isTPTMCWith_periodic hS hp i₀; omega
    have hstep_eq : (step : ℤ) = b i₀ - a i₀ + 1 := by
      dsimp only [step]; have := hab i₀; omega
    have hprod : b i₀ - a i₀ + 1 < (step : ℤ) * p i₀ := by nlinarith [hab i₀]
    simp only [s₁, Pi.add_apply, Combinatorics.Grid.intAxisPoint_apply_self, Set.mem_Icc]
      at hsi hs₁i
    omega
  have hneC : C₀ ≠ C₁ := fun hEq ↦ hs₁_not (hEq ▸ mem_inducedCompVerts.mpr ⟨hs₁S, rfl⟩)
  obtain ⟨C, -, hCuniq⟩ := hS.isTPTMC.existsUnique_comp s
  have hCC₀ : C = C₀ := (hCuniq C₀ (mem_truncSphere.mpr ⟨s, hsC₀, by simp⟩)).symm
  have hs_not : s ∉ truncSphere (inducedCompVerts S C₁) t := fun hmem ↦
    hneC (hCC₀.symm.trans (hCuniq C₁ hmem).symm)
  have hlt : t < truncDist s s₁ := by
    by_contra hle
    exact hs_not (mem_truncSphere.mpr ⟨s₁, mem_inducedCompVerts.mpr ⟨hs₁S, rfl⟩, by omega⟩)
  have := truncDist_le_add_one s s₁; omega

/-- Auxiliary predicate expressing that a periodic $t$-PTMC$[H]$ admits a tiling of $\mathbb{Z}^n$
by translates of a connected induced subgraph formed by the union of $m$ component spheres. -/
def HasTPTMCTiling (n t : ℕ) (H : Set (Fin n → ℤ)) (m : ℕ) (S : Set (Fin n → ℤ)) : Prop :=
  0 < m ∧ IsTPTMCWith n t H S ∧ (∃ p : Fin n → ℕ, IsPeriodic n p S) ∧
  ∃ (f : Fin m ↪ ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent)
    (Z : Set (Fin n → ℤ)),
    let T := ⋃ j : Fin m, truncSphere (inducedCompVerts S (f j)) t
    ((SimpleGraph.intLatticeGraph n).induce T).Connected ∧
    (Z.PairwiseDisjoint fun z ↦ (· + z) '' T) ∧ (⋃ z ∈ Z, (· + z) '' T) = Set.univ ∧
    (∀ z ∈ Z, ∀ j : Fin m, ∃ C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
      inducedCompVerts S C = (· + z) '' inducedCompVerts S (f j))

lemma hasTPTMCTiling_def (n t : ℕ) (H : Set (Fin n → ℤ)) (m : ℕ) (S : Set (Fin n → ℤ)) :
    HasTPTMCTiling n t H m S =
      (0 < m ∧ IsTPTMCWith n t H S ∧ (∃ p : Fin n → ℕ, IsPeriodic n p S) ∧
      ∃ (f : Fin m ↪ ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent)
        (Z : Set (Fin n → ℤ)),
        let T := ⋃ j : Fin m, truncSphere (inducedCompVerts S (f j)) t
        ((SimpleGraph.intLatticeGraph n).induce T).Connected ∧
        (Z.PairwiseDisjoint fun z ↦ (· + z) '' T) ∧ (⋃ z ∈ Z, (· + z) '' T) = Set.univ ∧
        (∀ z ∈ Z, ∀ j : Fin m,
          ∃ C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
            inducedCompVerts S C = (· + z) '' inducedCompVerts S (f j))) := rfl

/-- A periodic set $S \subseteq \mathbb{Z}^n$ is a $t$-PTMC$[H; m]$ if $m > 0$ is minimal among
connected-tile sphere tilings of $\Lambda_n$. -/
def IsTPTMCWithMultiplicity (n t : ℕ) (H : Set (Fin n → ℤ)) (m : ℕ)
    (S : Set (Fin n → ℤ)) : Prop :=
  HasTPTMCTiling n t H m S ∧ ∀ m', HasTPTMCTiling n t H m' S → m ≤ m'

lemma isTPTMCWithMultiplicity_def (n t : ℕ) (H : Set (Fin n → ℤ)) (m : ℕ)
    (S : Set (Fin n → ℤ)) : IsTPTMCWithMultiplicity n t H m S =
      (HasTPTMCTiling n t H m S ∧ ∀ m', HasTPTMCTiling n t H m' S → m ≤ m') := rfl

/-- A subset $S \subseteq \mathbb{Z}^n$ is a lattice $t$-PTMC$[H; m]$ if it is a $t$-PTMC$[H]$
invariant under a finite-index subgroup $L \le \mathbb{Z}^n$ admitting a fundamental region formed
by $m$ component spheres. -/
def IsLatticeTPTMCWithMultiplicity (n t : ℕ) (H : Set (Fin n → ℤ)) (m : ℕ)
    (S : Set (Fin n → ℤ)) : Prop :=
  0 < m ∧ IsTPTMCWith n t H S ∧ ∃ (L : AddSubgroup (Fin n → ℤ))
    (f : Fin m ↪ ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent),
    L.FiniteIndex ∧ (∀ v ∈ S, ∀ z ∈ L, v + z ∈ S) ∧
    IsFundamentalRegion L (⋃ j : Fin m, truncSphere (inducedCompVerts S (f j)) t)

lemma isLatticeTPTMCWithMultiplicity_def (n t : ℕ) (H : Set (Fin n → ℤ)) (m : ℕ)
    (S : Set (Fin n → ℤ)) : IsLatticeTPTMCWithMultiplicity n t H m S =
      (0 < m ∧ IsTPTMCWith n t H S ∧ ∃ (L : AddSubgroup (Fin n → ℤ))
        (f : Fin m ↪ ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent),
        L.FiniteIndex ∧ (∀ v ∈ S, ∀ z ∈ L, v + z ∈ S) ∧
        IsFundamentalRegion L (⋃ j : Fin m, truncSphere (inducedCompVerts S (f j)) t)) := rfl

/-- Every lattice $t$-PTMC$[H]$ is a lattice $t$-PTMC$[H; 1]$. -/
theorem IsLatticeTPTMC.isLatticeTPTMCWithMultiplicity {n t : ℕ} {H S : Set (Fin n → ℤ)}
    (h : IsLatticeTPTMC n t H S) : IsLatticeTPTMCWithMultiplicity n t H 1 S := by
  have hTPTMC := h.isTPTMCWith; rcases h with ⟨hT, hHfin, hHtr, L, C₀, hL, hC_all, hz_all⟩
  refine ⟨Nat.one_pos, hTPTMC, L, ⟨fun _ ↦ C₀, fun _ _ _ ↦ Subsingleton.elim _ _⟩, hL,
    fun v hv z hz ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨C, hvC⟩ := Set.mem_iUnion.mp ((iUnion_inducedCompVerts S).symm ▸ hv)
    obtain ⟨z₀, hz₀L, hCz₀⟩ := hC_all C; obtain ⟨Cz, hCz⟩ := hz_all (z₀ + z) (L.add_mem hz₀L hz)
    obtain ⟨x, hxC₀, rfl⟩ := hCz₀ ▸ hvC
    exact inducedCompVerts_subset S Cz (hCz ▸ ⟨x, hxC₀, funext fun j ↦ by simp; ring⟩)
  · obtain ⟨C, hCv, hCuniq⟩ := hT.existsUnique_comp v; obtain ⟨z, hzL, hCz⟩ := hC_all C
    have hvz : v - z ∈ truncSphere (inducedCompVerts S C₀) t := by
      rw [hCz, truncSphere_add] at hCv; obtain ⟨u, hu, rfl⟩ := hCv; simpa using hu
    refine ⟨v - z, ⟨Set.mem_iUnion.mpr ⟨0, hvz⟩, by simpa using hzL⟩, fun t' ⟨ht', hvt'⟩ ↦ ?_⟩
    obtain ⟨_, ht'⟩ := Set.mem_iUnion.mp ht'; let z' := v - t'
    obtain ⟨Cz', hCz'⟩ := hz_all z' hvt'
    have hCv' : v ∈ truncSphere (inducedCompVerts S Cz') t := by
      rw [hCz', truncSphere_add]; exact ⟨t', ht', by simp [z']⟩
    have hEq_z : (· + z) '' inducedCompVerts S C₀ = (· + z') '' inducedCompVerts S C₀ := by
      rw [← hCz, ← hCz', (hCuniq Cz' hCv').symm]
    have hC₀_fin : (inducedCompVerts S C₀).Finite := let ⟨z₀, hz₀⟩ := hHtr C₀; hz₀ ▸ hHfin.image _
    have hz_eq := eq_of_add_image_eq hC₀_fin
      (inducedCompVerts_nonempty (G := SimpleGraph.intLatticeGraph n) S C₀) hEq_z
    exact (show v - z = t' from by dsimp only [z'] at hz_eq; rw [hz_eq]; simp).symm

/-- A subset $S \subseteq \mathbb{Z}^n$ is a lattice $(t_0, t_1)$-PTMC$[H_0, H_1; m_0, m_1]$ if it
is a $(t_0, t_1)$-PTMC$[H_0, H_1]$ invariant under a finite-index subgroup $L \le \mathbb{Z}^n$
admitting a fundamental region of $m_0$ spheres around $H_0$-translates and $m_1$ around
$H_1$-translates. -/
def IsLatticeTwoRadiiPTMC (n t₀ t₁ m₀ m₁ : ℕ) (H₀ H₁ S : Set (Fin n → ℤ)) : Prop :=
  0 < m₀ ∧ 0 < m₁ ∧ IsTwoRadiiPTMC n t₀ t₁ H₀ H₁ S ∧
  ∃ L : AddSubgroup (Fin n → ℤ), L.FiniteIndex ∧ (∀ v ∈ S, ∀ z ∈ L, v + z ∈ S) ∧
    ∃ (f₀ : Fin m₀ ↪ ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent)
      (f₁ : Fin m₁ ↪ ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent),
      (∀ j, ∃ z, inducedCompVerts S (f₀ j) = (· + z) '' H₀) ∧
      (∀ j, ∃ z, inducedCompVerts S (f₁ j) = (· + z) '' H₁) ∧
      Disjoint (Set.range f₀) (Set.range f₁) ∧
      IsFundamentalRegion L ((⋃ j, truncSphere (inducedCompVerts S (f₀ j)) t₀) ∪
        (⋃ j, truncSphere (inducedCompVerts S (f₁ j)) t₁))

lemma isLatticeTwoRadiiPTMC_def (n t₀ t₁ m₀ m₁ : ℕ) (H₀ H₁ S : Set (Fin n → ℤ)) :
    IsLatticeTwoRadiiPTMC n t₀ t₁ m₀ m₁ H₀ H₁ S =
      (0 < m₀ ∧ 0 < m₁ ∧ IsTwoRadiiPTMC n t₀ t₁ H₀ H₁ S ∧
      ∃ L : AddSubgroup (Fin n → ℤ), L.FiniteIndex ∧ (∀ v ∈ S, ∀ z ∈ L, v + z ∈ S) ∧
        ∃ (f₀ : Fin m₀ ↪ ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent)
          (f₁ : Fin m₁ ↪ ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent),
          (∀ j, ∃ z, inducedCompVerts S (f₀ j) = (· + z) '' H₀) ∧
          (∀ j, ∃ z, inducedCompVerts S (f₁ j) = (· + z) '' H₁) ∧
          Disjoint (Set.range f₀) (Set.range f₁) ∧
          IsFundamentalRegion L ((⋃ j, truncSphere (inducedCompVerts S (f₀ j)) t₀) ∪
            (⋃ j, truncSphere (inducedCompVerts S (f₁ j)) t₁))) := rfl

/-- Underlying `IsTwoRadiiPTMC` property of a lattice two-radii PTMC. -/
lemma IsLatticeTwoRadiiPTMC.isTwoRadiiPTMC {n t₀ t₁ m₀ m₁ : ℕ} {H₀ H₁ S : Set (Fin n → ℤ)}
    (h : IsLatticeTwoRadiiPTMC n t₀ t₁ m₀ m₁ H₀ H₁ S) : IsTwoRadiiPTMC n t₀ t₁ H₀ H₁ S :=
  h.2.2.1

/-- Any $(1, 1)$-PTMC$[H_0, H_1]$ in $\Lambda_n$ is a PDS of $\Lambda_n$, hence a $1$-PTMC. -/
theorem isTwoRadiiPTMC_one_one_imp_isPDS {n : ℕ} {H₀ H₁ S : Set (Fin n → ℤ)}
    (h : IsTwoRadiiPTMC n 1 1 H₀ H₁ S) : IsPDS (SimpleGraph.intLatticeGraph n) S := by
  intro v hv
  obtain ⟨p, ⟨⟨z, hz⟩, hvp⟩, hpuniq⟩ := (h.2.2.2.2.2 v).1
  obtain ⟨w, ⟨hwC, hwmin⟩, hwuniq⟩ := (h.2.2.2.2.2 v).2 p ⟨z, hz⟩ hvp
  have hvp1 : v ∈ truncSphere (inducedCompVerts S p.2) 1 := by
    rcases (by omega : p.1 = 0 ∨ p.1 = 1) with hp1 | hp1 <;> simpa [hp1] using hvp
  obtain ⟨u₀, hu₀C, hdu₀⟩ := mem_truncSphere.mp hvp1
  have hdw : truncDist v w ≤ 1 := (hwmin u₀ hu₀C).trans hdu₀
  have hwS := inducedCompVerts_subset S p.2 hwC
  have hne0 : truncDist v w ≠ 0 := mt truncDist_eq_zero_iff.mp fun hEq ↦ hv (hEq ▸ hwS)
  refine ⟨w, ⟨hwS, (truncDist_eq_one_iff_adj v w).mp (by omega)⟩, fun s ⟨hsS, hadj⟩ ↦ ?_⟩
  let Cs := ((SimpleGraph.intLatticeGraph n).induce S).connectedComponentMk ⟨s, hsS⟩
  obtain ⟨i, zi, hCi⟩ := h.2.2.2.2.1 Cs
  have hvs : v ∈ truncSphere (inducedCompVerts S Cs) (if i = 0 then 1 else 1) := by
    have hmem : v ∈ truncSphere (inducedCompVerts S Cs) 1 := mem_truncSphere.mpr
      ⟨s, mem_inducedCompVerts.mpr ⟨hsS, rfl⟩, ((truncDist_eq_one_iff_adj v s).mpr hadj).le⟩
    rcases (by omega : i = 0 ∨ i = 1) with hi | hi <;> simp [hi, hmem]
  have hsC : s ∈ inducedCompVerts S p.2 :=
    (congrArg Prod.snd (hpuniq ⟨i, Cs⟩ ⟨⟨zi, hCi⟩, hvs⟩)) ▸ mem_inducedCompVerts.mpr ⟨hsS, rfl⟩
  have hds1 : truncDist v s = 1 := (truncDist_eq_one_iff_adj v s).mpr hadj
  refine hwuniq s ⟨hsC, fun w' hw'C ↦ ?_⟩
  have h0' : truncDist v w' ≠ 0 :=
    mt truncDist_eq_zero_iff.mp fun hEq ↦ hv (hEq ▸ inducedCompVerts_subset S p.2 hw'C)
  omega

end PeriodicityAndMultiplicity

/-! ### 3. Shared Piece-Decomposition and Box-Projection Helpers -/

section PieceHelpers

private lemma piece_mem_of_walk {n : ℕ} {ι : Type*} {S : Set (Fin n → ℤ)}
    {P : ι → Set (Fin n → ℤ)} (hS : S = ⋃ i, P i)
    (hdist : ∀ ⦃i j : ι⦄, i ≠ j → ∀ u ∈ P i, ∀ v ∈ P j, 3 ≤ Combinatorics.Grid.intL1Dist u v)
    {x y : { z : Fin n → ℤ // z ∈ S }} (wk : ((SimpleGraph.intLatticeGraph n).induce S).Walk x y)
    {k : ι} (hx : x.1 ∈ P k) : y.1 ∈ P k := by
  induction wk with
  | nil => exact hx
  | @cons x z y hadj q ih =>
    obtain ⟨k', hk'⟩ := Set.mem_iUnion.mp (by rw [← hS]; exact z.2)
    have hk_eq : k = k' := by
      by_contra hne
      have h3 := hdist hne x.1 hx z.1 hk'
      have h1 : Combinatorics.Grid.intL1Dist x.1 z.1 = 1 :=
        SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one.mp hadj
      omega
    exact ih (hk_eq ▸ hk')

/-- Connected component of `[⋃ j, P j]` corresponding to piece `P i`. -/
noncomputable def pieceComp {n : ℕ} {ι : Type*} (S : Set (Fin n → ℤ))
    (P : ι → Set (Fin n → ℤ)) (hS : S = ⋃ j, P j) (hne : ∀ i, (P i).Nonempty) (i : ι) :
    ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent :=
  ((SimpleGraph.intLatticeGraph n).induce S).connectedComponentMk
    ⟨(hne i).some, hS ▸ Set.mem_iUnion.mpr ⟨i, (hne i).some_mem⟩⟩

/-- When pieces `P i` induce connected subgraphs pairwise at $\ell_1$-distance at least `3`, the
vertex set of `pieceComp S P hS hne i` equals `P i`. -/
lemma inducedCompVerts_pieceComp {n : ℕ} {ι : Type*} {S : Set (Fin n → ℤ)}
    {P : ι → Set (Fin n → ℤ)} (hS : S = ⋃ j, P j)
    (hconn : ∀ i, ((SimpleGraph.intLatticeGraph n).induce (P i)).Connected)
    (hne : ∀ i, (P i).Nonempty)
    (hdist : ∀ ⦃i j : ι⦄, i ≠ j → ∀ u ∈ P i, ∀ v ∈ P j, 3 ≤ Combinatorics.Grid.intL1Dist u v)
    (i : ι) : inducedCompVerts S (pieceComp S P hS hne i) = P i := by
  ext u; rw [mem_inducedCompVerts]; constructor
  · rintro ⟨_, huComp⟩
    exact piece_mem_of_walk hS hdist (SimpleGraph.ConnectedComponent.exact huComp.symm).some
      (hne i).some_mem
  · intro huP; obtain ⟨wk⟩ := (hconn i) ⟨u, huP⟩ ⟨(hne i).some, (hne i).some_mem⟩
    let f : (SimpleGraph.intLatticeGraph n).induce (P i) →g
        (SimpleGraph.intLatticeGraph n).induce S :=
      ⟨fun ⟨x, hx⟩ ↦ ⟨x, hS ▸ Set.mem_iUnion.mpr ⟨i, hx⟩⟩, id⟩
    exact ⟨_, SimpleGraph.ConnectedComponent.sound ⟨wk.map f⟩⟩

/-- Every connected component of `[⋃ j, P j]` arises as `pieceComp ... i`. -/
lemma pieceComp_surjective {n : ℕ} {ι : Type*} {S : Set (Fin n → ℤ)}
    {P : ι → Set (Fin n → ℤ)} (hS : S = ⋃ j, P j)
    (hconn : ∀ i, ((SimpleGraph.intLatticeGraph n).induce (P i)).Connected)
    (hne : ∀ i, (P i).Nonempty)
    (hdist : ∀ ⦃i j : ι⦄, i ≠ j → ∀ u ∈ P i, ∀ v ∈ P j, 3 ≤ Combinatorics.Grid.intL1Dist u v)
    (C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent) :
    ∃ i : ι, C = pieceComp S P hS hne i := by
  obtain ⟨x, hxC⟩ := inducedCompVerts_nonempty (G := SimpleGraph.intLatticeGraph n) S C
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hS ▸ inducedCompVerts_subset S C hxC)
  rw [← inducedCompVerts_pieceComp hS hconn hne hdist i] at hxi
  obtain ⟨_, hx1⟩ := mem_inducedCompVerts.mp hxC; obtain ⟨_, hx2⟩ := mem_inducedCompVerts.mp hxi
  exact ⟨i, hx1.symm.trans hx2⟩

/-- Distinct piece indices correspond to distinct connected components under `pieceComp`. -/
lemma pieceComp_injective {n : ℕ} {ι : Type*} {S : Set (Fin n → ℤ)}
    {P : ι → Set (Fin n → ℤ)} (hS : S = ⋃ j, P j)
    (hconn : ∀ i, ((SimpleGraph.intLatticeGraph n).induce (P i)).Connected)
    (hne : ∀ i, (P i).Nonempty)
    (hdist : ∀ ⦃i j : ι⦄, i ≠ j → ∀ u ∈ P i, ∀ v ∈ P j, 3 ≤ Combinatorics.Grid.intL1Dist u v) :
    Function.Injective (pieceComp S P hS hne) := fun i j hEq ↦ by
  by_contra hij
  have hx₁ : (hne i).some ∈ P i := (hne i).some_mem
  have hx₂ : (hne i).some ∈ P j := by
    rw [← inducedCompVerts_pieceComp hS hconn hne hdist j, ← hEq,
      inducedCompVerts_pieceComp hS hconn hne hdist i]; exact hx₁
  have h3 := hdist hij _ hx₁ _ hx₂; simp at h3

/-- Unique closest point in the coordinate box $\prod_i [a_i, b_i]$ with respect to `truncDist`
from a point `u` in its $\ell_\infty$ $1$-neighborhood. -/
lemma boxClosest_le {n : ℕ} {a b u s' : Fin n → ℤ} (hab : ∀ i, a i ≤ b i)
    (hu : ∀ i, a i - 1 ≤ u i ∧ u i ≤ b i + 1) (hs' : ∀ i, a i ≤ s' i ∧ s' i ≤ b i)
    (hinf' : Combinatorics.Grid.intLInfDist u s' ≤ 1) :
    let s := fun i ↦ min (max (u i) (a i)) (b i)
    truncDist u s ≤ truncDist u s' ∧ (truncDist u s' ≤ truncDist u s → s' = s) := by
  intro s
  have hinf_s : Combinatorics.Grid.intLInfDist u s ≤ 1 :=
    Combinatorics.Grid.intLInfDist_le_iff.mpr fun i ↦ by
      have := hu i; have := hab i; dsimp only [s]; omega
  rw [truncDist_def u s, ite_eq_left_iff.mpr fun h ↦ absurd hinf_s h,
    truncDist_def u s', ite_eq_left_iff.mpr fun h ↦ absurd hinf' h]
  have hcoord : ∀ i, (u i - s i).natAbs ≤ (u i - s' i).natAbs := fun i ↦ by
    have := hu i; have := hs' i; have := hab i; dsimp only [s]; omega
  have hle : Combinatorics.Grid.intL1Dist u s ≤ Combinatorics.Grid.intL1Dist u s' := by
    rw [Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def,
      Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def]
    exact Finset.sum_le_sum fun i _ ↦ hcoord i
  refine ⟨hle, fun hge ↦ funext fun i ↦ ?_⟩
  have heq : (u i - s' i).natAbs = (u i - s i).natAbs := by
    by_contra hne
    have hlt : Combinatorics.Grid.intL1Dist u s < Combinatorics.Grid.intL1Dist u s' :=
      Finset.sum_lt_sum (fun j _ ↦ hcoord j)
        ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hcoord i) (Ne.symm hne)⟩
    omega
  have := (Combinatorics.Grid.intLInfDist_le_iff.mp hinf') i
  have := hu i; have := hs' i; have := hab i; dsimp only [s] at *; omega

end PieceHelpers

end Papers.arxiv_2107_13615
