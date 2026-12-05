module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeid Alikhani, Mohammad Hadi Shekarriz,
   "The number of distinguishing colorings of a Cartesian product graph", arXiv:2108.00635,
   https://arxiv.org/abs/2108.00635, DOI: https://doi.org/10.2989/16073606.2023.2274580.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2108_00635.CartesianPrime
public import Papers.arxiv_2108_00635.Defs

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Distinguishing Benchmarks and Thresholds of Cartesian Products of Prime Graphs

This module formalizes under standard Lean axioms the distinguishing-number, coloring-orbit, and
distinguishing-threshold benchmarks for complete bipartite graphs, path graphs, and cycle graphs,
together with automorphism cycle-count bounds and distinguishing-threshold formulas for Cartesian
products, Cartesian powers, and mixed Cartesian prime factorizations.

## Main declarations

- **Cycle-count bounds**: `Iso.autCycleCount_conj`, `autCycleCount_boxProdCongr_le`,
  `autCycleCount_boxProdCongr_refl`.
- **Benchmarks**: `distinguishingNumber_completeBipartiteGraph`, `distinguishingNumber_pathGraph`,
  `distinguishingNumber_cycleGraph_three`, `distinguishingNumber_cycleGraph_four`,
  `distinguishingNumber_cycleGraph_five`, `distinguishingNumber_cycleGraph_of_six_le`,
  `pow_div_le_pow_pathGraph`, `two_dvd_pow_sub_pow_pathGraph`,
  `distColoringOrbitCount_pathGraph_nat`, `distColoringOrbitCount_pathGraph`,
  `distColoringOrbitCount_pathGraph_one`, `distColoringOrbitCount_pathGraph_one_rat_ne`,
  `distinguishingThreshold_pathGraph_nat`, `distinguishingThreshold_pathGraph`,
  `distinguishingThreshold_cycleGraph_nat`, `distinguishingThreshold_cycleGraph`.
- **Prime-product and power thresholds**:
  `distinguishingThreshold_piBoxProd_of_factorAutSubgroup_eq_top`,
  `distinguishingThreshold_piBoxProd`, `distinguishingThreshold_boxProd_of_isEmpty_iso`,
  `two_dvd_card_pow_mul_succ`, `distinguishingThreshold_boxPower`,
  `distinguishingThreshold_boxPower_rat`, `distinguishingThreshold_boxProd_self`,
  `distinguishingThreshold_boxProd_self_rat`.
- **Mixed powers, counterexamples, and non-vacuity**:
  `factorAutSubgroup_piBoxProd_boxPower_eq_top`, `card_boxPower_dvd_card_piBoxProd_boxPower`,
  `distinguishingThreshold_piBoxProd_boxPower`, `distinguishingThreshold_piBoxProd_boxPower_rat`,
  `distinguishingThreshold_piBoxProd_boxPower_of_one_le`,
  `distinguishingThreshold_pathTwoSq_box_pathThreeSq`,
  `distinguishingThreshold_pathTwoSq_box_pathThreeSq_ne_unrepaired`,
  `distinguishingThreshold_pathTwo_box_pathThree_mixed`,
  `distinguishingThreshold_pathTwo_box_pathThree_ne_unrepaired`,
  `mixedPrimePowerWitnessFamily`, `distinguishingThreshold_mixedPrimePowerWitness`.

## Source correspondence

Corresponds to `arXiv:2108.00635` (`v1`, `main.tex`): Section 1
(lines 164–165), Section 2.1 (lines 185, 192), and Section 4 (`\label{theta-cart-1}` lines 376–386,
`\label{theta-cart-2}` lines 390–398, and Theorem 4.3 lines 402–405).

## Formalization Notes

1. **Section 2.1, line 185 ($n = 1$ boundary for $\Phi_k(P_n)$)**: Valid for $n \ge 2$
   (`distColoringOrbitCount_pathGraph`); at $n = 1$, $\Phi_k(P_1) = k \ne 0$ for all $k \ge 1$
   (`distColoringOrbitCount_pathGraph_one`, `distColoringOrbitCount_pathGraph_one_rat_ne`).
2. **Section 4, lines 402–405 (omitted $+ 1$ in mixed-power threshold)**: Omitting $+ 1$ gives $27$
   vs $\theta = 28$ on $P_2^2 \square P_3^2$ and $4$ vs $\theta = 5$ on $P_2 \square P_3$; see
   `distinguishingThreshold_piBoxProd_boxPower`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2108_00635

/-! ### 1. Floor/Ceiling Helpers and Permutation/Automorphism Cycle-Count Bounds -/

section CycleCountBounds

private lemma natCeil_rat_div_two (n : ℕ) : ⌈(n : ℚ) / 2⌉₊ = (n + 1) / 2 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [show ((2 * m : ℕ) : ℚ) / 2 = (m : ℚ) by push_cast; ring, Nat.ceil_natCast]; omega
  · rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, Nat.ceil_eq_iff (by omega)]
    refine ⟨?_, ?_⟩ <;> push_cast <;> linarith

private lemma natFloor_rat_div_two (n : ℕ) : ⌊(n : ℚ) / 2⌋₊ = n / 2 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [show ((2 * m : ℕ) : ℚ) / 2 = (m : ℚ) by push_cast; ring, Nat.floor_natCast]; omega
  · rw [show (2 * m + 1) / 2 = m by omega, Nat.floor_eq_iff (by positivity)]
    refine ⟨?_, ?_⟩ <;> push_cast <;> linarith

private noncomputable def permCycleCount {X : Type*} (σ : Equiv.Perm X) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ))

private lemma autCycleCount_eq_permCycleCount {V : Type*} {G : SimpleGraph V} (α : G ≃g G) :
    autCycleCount α = permCycleCount α.toEquiv := autCycleCount_def α

private def permConjHom {X Y : Type*} (e : X ≃ Y) : Equiv.Perm X →* Equiv.Perm Y where
  toFun τ := e.symm.trans (τ.trans e)
  map_one' := by ext y; simp
  map_mul' _ _ := by ext y; simp

private lemma permCycleCount_congr {X Y : Type*} (e : X ≃ Y) (σ : Equiv.Perm X) :
    permCycleCount (permConjHom e σ) = permCycleCount σ := by
  have hzpow : ∀ (z : ℤ) (x : X), ((permConjHom e σ) ^ z) (e x) = e ((σ ^ z) x) := fun z x ↦ by
    rw [← (permConjHom e).map_zpow σ z]
    change e ((σ ^ z) (e.symm (e x))) = e ((σ ^ z) x); rw [e.symm_apply_apply]
  have hsc : ∀ x₁ x₂ : X, (permConjHom e σ).SameCycle (e x₁) (e x₂) ↔ σ.SameCycle x₁ x₂ :=
    fun x₁ x₂ ↦ exists_congr fun z ↦ by rw [hzpow z x₁, e.injective.eq_iff]
  exact Nat.card_congr
    { toFun := Quotient.lift (fun y ↦ Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (e.symm y))
        fun y₁ y₂ hy ↦ Quotient.sound ((hsc _ _).mp <| by
          have hy' : (permConjHom e σ).SameCycle y₁ y₂ := hy
          rwa [e.apply_symm_apply, e.apply_symm_apply])
      invFun := Quotient.lift
        (fun x ↦ Quotient.mk (Equiv.Perm.SameCycle.setoid (permConjHom e σ)) (e x))
        fun x₁ x₂ hx ↦ Quotient.sound ((hsc x₁ x₂).mpr hx)
      left_inv := Quotient.ind fun y ↦ by change Quotient.mk _ (e (e.symm y)) = _; simp
      right_inv := Quotient.ind fun x ↦ by change Quotient.mk _ (e.symm (e x)) = _; simp }

/-- Conjugating a graph automorphism by a graph isomorphism `e : G ≃g H` preserves its cycle count
`autCycleCount`. -/
theorem Iso.autCycleCount_conj {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (α : G ≃g G) :
    autCycleCount ((e.symm.trans α).trans e) = autCycleCount α := by
  rw [autCycleCount_eq_permCycleCount, autCycleCount_eq_permCycleCount]
  exact permCycleCount_congr e.toEquiv α.toEquiv

private noncomputable def permCycleDoubleMap {X : Type*} [DecidableEq X] (σ : Equiv.Perm X) :
    Bool × Quotient (Equiv.Perm.SameCycle.setoid σ) → X ⊕ {x : X // σ x = x}
  | (false, q) => Sum.inl q.out
  | (true, q) => if h : σ q.out = q.out then Sum.inr ⟨q.out, h⟩ else Sum.inl (σ q.out)

private lemma permCycleDoubleMap_injective {X : Type*} [DecidableEq X] (σ : Equiv.Perm X) :
    Function.Injective (permCycleDoubleMap σ) := by
  let Q := Quotient (Equiv.Perm.SameCycle.setoid σ)
  have hmk : ∀ {a b : Q}, a.out = b.out → a = b := fun {a b} h ↦ by
    rw [← Quotient.out_eq a, ← Quotient.out_eq b, h]
  have hfix_of_out_eq : ∀ {a b : Q}, a.out = σ b.out → σ b.out = b.out := fun {a b} h ↦ by
    have hab : a = b := by
      rw [← Quotient.out_eq a, ← Quotient.out_eq b, h]
      exact Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr .rfl)
    exact hab ▸ h.symm
  rintro ⟨b₁, q₁⟩ ⟨b₂, q₂⟩ heq; cases b₁ <;> cases b₂
  · exact Prod.ext rfl (hmk (Sum.inl.inj heq))
  · by_cases h₂ : σ q₂.out = q₂.out <;> simp only [permCycleDoubleMap, h₂, ↓reduceDIte] at heq
    · exact nomatch heq
    · exact absurd (hfix_of_out_eq (Sum.inl.inj heq)) h₂
  · by_cases h₁ : σ q₁.out = q₁.out <;> simp only [permCycleDoubleMap, h₁, ↓reduceDIte] at heq
    · exact nomatch heq
    · exact absurd (hfix_of_out_eq (Sum.inl.inj heq).symm) h₁
  · by_cases h₁ : σ q₁.out = q₁.out <;> by_cases h₂ : σ q₂.out = q₂.out <;>
      simp only [permCycleDoubleMap, h₁, h₂, ↓reduceDIte] at heq
    · exact Prod.ext rfl (hmk (congrArg Subtype.val (Sum.inr.inj heq)))
    · exact nomatch heq
    · exact nomatch heq
    · exact Prod.ext rfl (hmk (σ.injective (Sum.inl.inj heq)))

private lemma two_mul_permCycleCount_le_card_add_card_fixed {X : Type*} [Fintype X]
    (σ : Equiv.Perm X) :
    2 * permCycleCount σ ≤ Fintype.card X + Nat.card {x : X // σ x = x} := by
  classical
  simpa [permCycleCount, Nat.card_prod, Nat.card_sum, Nat.card_eq_fintype_card] using
    Nat.card_le_card_of_injective (permCycleDoubleMap σ) (permCycleDoubleMap_injective σ)

private lemma two_mul_permCycleCount_eq_card_add_card_fixed_of_involutive {X : Type*} [Fintype X]
    {σ : Equiv.Perm X} (hinv : Function.Involutive σ) :
    2 * permCycleCount σ = Fintype.card X + Nat.card {x : X // σ x = x} := by
  classical
  have hpow : ∀ (n : ℕ) (u : X), (σ ^ n) u = u ∨ (σ ^ n) u = σ u := fun n ↦ by
    induction n with
    | zero => exact fun _ ↦ Or.inl rfl
    | succ n ih =>
      intro u; rw [pow_succ', Equiv.Perm.mul_apply]
      exact (ih u).elim (fun h ↦ Or.inr (congrArg σ h))
        (fun h ↦ Or.inl ((congrArg σ h).trans (hinv u)))
  have hsc : ∀ {u v : X}, σ.SameCycle u v → v = u ∨ v = σ u := by
    rintro u v ⟨z, rfl⟩; rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
    · rw [zpow_natCast]; exact hpow n u
    · let w := (σ ^ (-(n : ℤ))) u
      have hw : (σ ^ n) w = u := by
        rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
          Equiv.Perm.one_apply]
      exact (hpow n w).elim (fun h ↦ Or.inl (h.symm.trans hw))
        (fun h ↦ Or.inr ((hinv w).symm.trans (congrArg σ (h.symm.trans hw))))
  have hg_surj : Function.Surjective (permCycleDoubleMap σ) := by
    rintro (x | ⟨x, hx⟩)
    · let q := Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x
      rcases hsc (Quotient.exact (Quotient.out_eq q)) with hxq | hxq
      · exact ⟨(false, q), congrArg Sum.inl hxq.symm⟩
      · by_cases hfix : σ q.out = q.out
        · exact ⟨(false, q), congrArg Sum.inl (hfix.symm.trans hxq.symm)⟩
        · exact ⟨(true, q), by simp only [permCycleDoubleMap, dite_eq_right hfix, hxq]⟩
    · let q := Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x
      have hout : q.out = x := (Quotient.exact (Quotient.out_eq q)).eq_of_right hx
      have hfix : σ q.out = q.out := by rw [hout, hx]
      exact ⟨(true, q), by
        simp only [permCycleDoubleMap, dite_eq_left hfix]
        exact congrArg Sum.inr (Subtype.ext hout)⟩
  have heqv := Equiv.ofBijective (permCycleDoubleMap σ) ⟨permCycleDoubleMap_injective σ, hg_surj⟩
  simpa [permCycleCount, Nat.card_prod, Nat.card_sum, Nat.card_eq_fintype_card] using
    Nat.card_congr heqv

private def permProdCongrHom (X Y : Type*) :
    Equiv.Perm X × Equiv.Perm Y →* Equiv.Perm (X × Y) where
  toFun p := p.1.prodCongr p.2
  map_one' := by ext ⟨x, y⟩ <;> rfl
  map_mul' _ _ := by ext ⟨x, y⟩ <;> rfl

private lemma permProdCongr_zpow {X Y : Type*} (σ : Equiv.Perm X) (τ : Equiv.Perm Y) (z : ℤ)
    (x : X) (y : Y) :
    ((permProdCongrHom X Y (σ, τ)) ^ z) (x, y) = ((σ ^ z) x, (τ ^ z) y) :=
  DFunLike.congr_fun ((permProdCongrHom X Y).map_zpow (σ, τ) z).symm (x, y)

private lemma permCycleCount_prodCongr_le {X Y : Type*} [Finite X] [Fintype Y]
    (σ : Equiv.Perm X) (τ : Equiv.Perm Y) :
    permCycleCount (permProdCongrHom X Y (σ, τ)) ≤ permCycleCount σ * Fintype.card Y := by
  let QX := Quotient (Equiv.Perm.SameCycle.setoid σ)
  let QXY := Quotient (Equiv.Perm.SameCycle.setoid (permProdCongrHom X Y (σ, τ)))
  let f : QX × Y → QXY := fun ⟨c, y⟩ ↦ Quotient.mk _ (c.out, y)
  have hf : Function.Surjective f := Quotient.ind fun ⟨x, y⟩ ↦ by
    let c : QX := Quotient.mk _ x
    obtain ⟨z, hz⟩ : σ.SameCycle c.out x := Quotient.exact (Quotient.out_eq c)
    refine ⟨(c, (τ ^ (-z)) y), Quotient.sound ⟨z, ?_⟩⟩
    rw [permProdCongr_zpow, hz, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
      Equiv.Perm.one_apply]
  simpa [permCycleCount, QX, QXY, Nat.card_prod, Nat.card_eq_fintype_card] using
    Nat.card_le_card_of_surjective f hf

private lemma permCycleCount_prodCongr_one {X Y : Type*} [Fintype Y] (σ : Equiv.Perm X) :
    permCycleCount (permProdCongrHom X Y (σ, 1)) = permCycleCount σ * Fintype.card Y := by
  let QX := Quotient (Equiv.Perm.SameCycle.setoid σ)
  let QXY := Quotient (Equiv.Perm.SameCycle.setoid (permProdCongrHom X Y (σ, 1)))
  let f : QX × Y → QXY := fun ⟨c, y⟩ ↦ Quotient.mk _ (c.out, y)
  have hf_inj : Function.Injective f := by
    rintro ⟨c₁, y₁⟩ ⟨c₂, y₂⟩ heq
    obtain ⟨z, hz⟩ : (permProdCongrHom X Y (σ, 1)).SameCycle (c₁.out, y₁) (c₂.out, y₂) :=
      Quotient.exact heq
    rw [permProdCongr_zpow, one_zpow, Equiv.Perm.one_apply] at hz
    refine Prod.ext ?_ (Prod.mk.inj hz).2
    rw [← Quotient.out_eq c₁, ← Quotient.out_eq c₂]; exact Quotient.sound ⟨z, (Prod.mk.inj hz).1⟩
  have hf_surj : Function.Surjective f := Quotient.ind fun ⟨x, y⟩ ↦ by
    let c : QX := Quotient.mk _ x
    obtain ⟨z, hz⟩ : σ.SameCycle c.out x := Quotient.exact (Quotient.out_eq c)
    refine ⟨(c, y), Quotient.sound ⟨z, ?_⟩⟩
    rw [permProdCongr_zpow, hz, one_zpow, Equiv.Perm.one_apply]
  simpa [permCycleCount, QX, QXY, Nat.card_prod, Nat.card_eq_fintype_card] using
    (Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)).symm

/-- For any automorphisms `β : G ≃g G` and `α : H ≃g H` of finite graphs, the Cartesian product
automorphism `Iso.boxProdCongr β α` has at most `autCycleCount β * Fintype.card W` cycles. -/
theorem autCycleCount_boxProdCongr_le {V W : Type*} [Finite V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (β : G ≃g G) (α : H ≃g H) :
    autCycleCount (Iso.boxProdCongr β α) ≤ autCycleCount β * Fintype.card W := by
  rw [autCycleCount_eq_permCycleCount, autCycleCount_eq_permCycleCount]
  exact permCycleCount_prodCongr_le β.toEquiv α.toEquiv

/-- Acting by `β` on `G` and the identity `1` on `H` yields exact cycle count
`autCycleCount β * Fintype.card W`. -/
@[simp]
theorem autCycleCount_boxProdCongr_refl {V W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (β : G ≃g G) :
    autCycleCount (Iso.boxProdCongr β (1 : H ≃g H)) = autCycleCount β * Fintype.card W := by
  rw [autCycleCount_eq_permCycleCount, autCycleCount_eq_permCycleCount]
  exact permCycleCount_prodCongr_one β.toEquiv

end CycleCountBounds

/-! ### 2. Path, Cycle, and Complete-Bipartite Distinguishing Benchmarks -/

section Benchmarks

private lemma inj_inl_of_distinguishing_completeBipartite {n : ℕ} {K : Type*}
    {c : Fin n ⊕ Fin n → K}
    (hc : (completeBipartiteGraph (Fin n) (Fin n)).IsDistinguishingVertexColoring c) :
    Function.Injective (fun i : Fin n ↦ c (Sum.inl i)) := by
  intro i₁ i₂ heq; dsimp only at heq; by_contra hne
  let α := SimpleGraph.completeBipartiteGraphCongr (W₁ := Fin n) (W₂ := Fin n)
    (Equiv.swap i₁ i₂) 1
  have hpres : c ∘ α = c := funext fun x ↦ by
    rcases x with i | _
    · change c (Sum.inl (Equiv.swap i₁ i₂ i)) = c (Sum.inl i)
      rcases eq_or_ne i i₁ with rfl | h1
      · rw [Equiv.swap_apply_left, heq]
      · rcases eq_or_ne i i₂ with rfl | h2
        · rw [Equiv.swap_apply_right, heq]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    · rfl
  exact hne (by simpa [α] using (Sum.inl.inj (DFunLike.congr_fun (hc α hpres) (Sum.inl i₁))).symm)

/-- For every `n ≥ 1`, the balanced complete bipartite graph $K_{n,n}$ on `Fin n ⊕ Fin n` has
distinguishing number $D(K_{n,n}) = n + 1$. -/
theorem distinguishingNumber_completeBipartiteGraph {n : ℕ} (hn : 1 ≤ n) :
    distinguishingNumber (completeBipartiteGraph (Fin n) (Fin n)) = n + 1 := by
  let G := completeBipartiteGraph (Fin n) (Fin n)
  let swapIso : G ≃g G :=
    { toEquiv := Equiv.sumComm (Fin n) (Fin n)
      map_rel_iff' := by rintro (_ | _) (_ | _) <;> simp [G] }
  refine le_antisymm ?_ ?_
  · rw [distinguishingNumber_le_iff G, isDistinguishable_iff]
    let c : Fin n ⊕ Fin n → Fin (n + 1) := Sum.elim Fin.castSucc Fin.succ
    refine ⟨c, fun φ hφ ↦ ?_⟩
    let v₀ : Fin n := ⟨0, hn⟩
    have hv₀_eq : φ (Sum.inl v₀) = Sum.inl v₀ := by
      have hc0 : c (φ (Sum.inl v₀)) = 0 := by simpa [c, v₀] using congrFun hφ (Sum.inl v₀)
      rcases himg : φ (Sum.inl v₀) with i | j
      · refine congrArg Sum.inl (Fin.ext ?_)
        have hv := congrArg Fin.val hc0; simpa [c, himg] using hv
      · rw [himg] at hc0; exact absurd hc0 (Fin.succ_ne_zero j)
    have hfix_inr : ∀ j : Fin n, φ (Sum.inr j) = Sum.inr j := fun j ↦ by
      have hadj' : G.Adj (Sum.inl v₀) (φ (Sum.inr j)) := by
        rw [← hv₀_eq]; exact φ.map_adj_iff.mpr (by simp [G])
      rcases himg : φ (Sum.inr j) with i' | j'
      · rw [himg] at hadj'; simp [G] at hadj'
      · have hcj := congrFun hφ (Sum.inr j)
        rw [Function.comp_apply, himg] at hcj; exact congrArg Sum.inr (Fin.succ_inj.mp hcj)
    ext x; rcases x with i | j
    · rcases himg : φ (Sum.inl i) with i' | j'
      · have hci := congrFun hφ (Sum.inl i)
        rw [Function.comp_apply, himg] at hci; exact congrArg Sum.inl (Fin.castSucc_injective n hci)
      · exact nomatch φ.injective (himg.trans (hfix_inr j').symm)
    · exact hfix_inr j
  · obtain ⟨c, hc⟩ := isDistinguishable_iff.mp (isDistinguishable_distinguishingNumber G)
    have hc_swap : G.IsDistinguishingVertexColoring (c ∘ swapIso) := fun φ hφ ↦ by
      have h1 := hc ((swapIso.symm.trans φ).trans swapIso)
        (funext fun x ↦ by simpa [Function.comp_apply] using congrFun hφ (swapIso.symm x))
      ext x; simpa using congrArg swapIso.symm (DFunLike.congr_fun h1 (swapIso x))
    have hcL_inj := inj_inl_of_distinguishing_completeBipartite hc
    have hcR_inj := inj_inl_of_distinguishing_completeBipartite hc_swap
    have hnd : n ≤ distinguishingNumber G := by simpa using Fintype.card_le_of_injective _ hcL_inj
    by_contra hlt; have hdn : distinguishingNumber G = n :=
      le_antisymm (Nat.lt_succ_iff.mp (not_le.mp hlt)) hnd
    let fL : Fin n → Fin n := fun i ↦ Fin.cast hdn (c (Sum.inl i))
    let fR : Fin n → Fin n := fun j ↦ Fin.cast hdn (c (Sum.inr j))
    let eL := Equiv.ofBijective fL ((Fintype.bijective_iff_injective_and_card fL).mpr
      ⟨(Fin.castOrderIso hdn).injective.comp hcL_inj, rfl⟩)
    let eR := Equiv.ofBijective fR ((Fintype.bijective_iff_injective_and_card fR).mpr
      ⟨(Fin.castOrderIso hdn).injective.comp hcR_inj, rfl⟩)
    let τ : G ≃g G :=
      { toEquiv := ((eL.trans eR.symm).sumCongr (eR.trans eL.symm)).trans (Equiv.sumComm _ _)
        map_rel_iff' := by rintro (_ | _) (_ | _) <;> simp [G] }
    have hτ : c ∘ τ = c := funext fun x ↦ (Fin.castOrderIso hdn).injective <| by
      rcases x with i | j
      · exact eR.apply_symm_apply (eL i)
      · exact eL.apply_symm_apply (eR j)
    exact nomatch DFunLike.congr_fun (hc τ hτ) (Sum.inl ⟨0, hn⟩)

/-- For every `n ≥ 2`, the path graph $P_n$ (`SimpleGraph.pathGraph n`) has distinguishing number
$D(P_n) = 2$. -/
theorem distinguishingNumber_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    distinguishingNumber (SimpleGraph.pathGraph n) = 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine le_antisymm ?_ ?_
  · rw [distinguishingNumber_le_iff, isDistinguishable_iff]
    let c : Fin n → Fin 2 := fun x ↦ if x.val = 0 then 1 else 0
    refine ⟨c, fun φ hφ ↦ (aut_pathGraph_eq_one_or_rev hn φ).elim id fun hrev ↦ ?_⟩
    subst hrev; have h0 := congrFun hφ ⟨0, by omega⟩
    simp only [Function.comp_apply, TauCeti.pathGraphRevIso_apply, c, Fin.val_rev] at h0
    simp [show n - 1 ≠ 0 by omega] at h0
  · have hge := one_le_distinguishingNumber (SimpleGraph.pathGraph n)
    have hne1 : distinguishingNumber (SimpleGraph.pathGraph n) ≠ 1 := by
      rw [ne_eq, distinguishingNumber_eq_one_iff, SimpleGraph.isAsymmetric_iff_forall_eq_one]
      exact fun hall ↦ pathGraphRevIso_ne_one hn (hall (TauCeti.pathGraphRevIso n))
    omega

/-- The 3-cycle $C_3$ (`SimpleGraph.cycleGraph 3`) has distinguishing number $D(C_3) = 3$. -/
theorem distinguishingNumber_cycleGraph_three :
    distinguishingNumber (SimpleGraph.cycleGraph 3) = 3 := by
  rw [show SimpleGraph.cycleGraph 3 = completeGraph (Fin 3) by
    ext x y; simp only [cycleGraph_adj, completeGraph_eq_top, top_adj]; revert x y; decide,
    distinguishingNumber_completeGraph]

private lemma zero_sub_one_ne_one_fin {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (0 : Fin n) - 1 ≠ 1 := fun hv ↦ by
  have htwo : (1 : Fin n) + 1 = 0 := (sub_eq_iff_eq_add.mp hv).symm
  have h1_val : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hval := congrArg Fin.val htwo
  rw [Fin.val_add, h1_val, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval; omega

private lemma cycleGraph_aut_eq_one_of_fix_zero_one_aux {n : ℕ} (hn : 3 ≤ n) [NeZero n]
    {φ : SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph n} (h0 : φ 0 = 0) (h1 : φ 1 = 1) :
    φ = 1 := by
  rcases aut_cycleGraph_eq_rot_or_refl hn φ with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · have ha : a = 0 := by simpa using h0
    subst ha; ext x; simp
  · have ha : a = 0 := by simpa using h0
    subst ha; exact absurd h1 (zero_sub_one_ne_one_fin hn)

private lemma distinguishingNumber_cycleGraph_le_three {n : ℕ} (hn : 3 ≤ n) :
    distinguishingNumber (SimpleGraph.cycleGraph n) ≤ 3 := by
  have : NeZero n := ⟨by omega⟩
  have h1_val : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rw [distinguishingNumber_le_iff, isDistinguishable_iff]
  let c : Fin n → Fin 3 := fun x ↦ if x.val = 0 then 0 else if x.val = 1 then 1 else 2
  refine ⟨c, fun φ hφ ↦ cycleGraph_aut_eq_one_of_fix_zero_one_aux hn ?_ ?_⟩
  · have hc0 : c (φ 0) = 0 := by simpa [c] using congrFun hφ 0
    dsimp only [c] at hc0; split_ifs at hc0 with hz <;> first | exact Fin.ext hz | exact nomatch hc0
  · have hc1 : c (φ 1) = 1 := by
      have h := congrFun hφ 1; dsimp only [Function.comp_apply, c] at h; rw [h1_val] at h; exact h
    dsimp only [c] at hc1; split_ifs at hc1 with _ h1 <;>
      first | exact Fin.ext (h1.trans h1_val.symm) | exact nomatch hc1

/-- The 4-cycle $C_4$ (`SimpleGraph.cycleGraph 4`) has distinguishing number $D(C_4) = 3$. -/
theorem distinguishingNumber_cycleGraph_four :
    distinguishingNumber (SimpleGraph.cycleGraph 4) = 3 := by
  refine le_antisymm (distinguishingNumber_cycleGraph_le_three (by omega)) ?_
  by_contra hlt
  obtain ⟨c, hc⟩ := isDistinguishable_iff.mp
    ((distinguishingNumber_le_iff (SimpleGraph.cycleGraph 4)).mp (by omega : _ ≤ 2))
  have hcases : ∀ c0 c1 c2 c3 : Fin 2,
      (c0 = c2) ∨ (c1 = c3) ∨ (c0 = c1 ∧ c2 = c3) ∨ (c0 = c3 ∧ c1 = c2) := by decide
  have hrefl : ∀ (a x : Fin 4), a - x ≠ x → (∀ y : Fin 4, c (a - y) = c y) → False :=
    fun a x hne hp ↦ hne (DFunLike.congr_fun (hc (cycleGraphReflIso 4 a) (funext hp)) x)
  rcases hcases (c 0) (c 1) (c 2) (c 3) with h02 | h13 | ⟨h01, h23⟩ | ⟨h03, h12⟩
  · exact hrefl 2 0 (by decide) fun y ↦ by fin_cases y <;> first | rfl | exact h02 | exact h02.symm
  · exact hrefl 0 1 (by decide) fun y ↦ by fin_cases y <;> first | rfl | exact h13 | exact h13.symm
  · exact hrefl 1 0 (by decide) fun y ↦ by
      fin_cases y <;> first | exact h01 | exact h01.symm | exact h23 | exact h23.symm
  · exact hrefl 3 0 (by decide) fun y ↦ by
      fin_cases y <;> first | exact h03 | exact h03.symm | exact h12 | exact h12.symm

/-- The 5-cycle $C_5$ (`SimpleGraph.cycleGraph 5`) has distinguishing number $D(C_5) = 3$. -/
theorem distinguishingNumber_cycleGraph_five :
    distinguishingNumber (SimpleGraph.cycleGraph 5) = 3 := by
  refine le_antisymm (distinguishingNumber_cycleGraph_le_three (by omega)) ?_
  by_contra hlt
  obtain ⟨c, hc⟩ := isDistinguishable_iff.mp
    ((distinguishingNumber_le_iff (SimpleGraph.cycleGraph 5)).mp (by omega : _ ≤ 2))
  have hcases : ∀ c0 c1 c2 c3 c4 : Fin 2,
      (c1 = c4 ∧ c2 = c3) ∨ (c0 = c1 ∧ c2 = c4) ∨ (c0 = c2 ∧ c3 = c4) ∨
      (c0 = c3 ∧ c1 = c2) ∨ (c0 = c4 ∧ c1 = c3) := by decide
  have hrefl : ∀ (a x : Fin 5), a - x ≠ x → (∀ y : Fin 5, c (a - y) = c y) → False :=
    fun a x hne hp ↦ hne (DFunLike.congr_fun (hc (cycleGraphReflIso 5 a) (funext hp)) x)
  rcases hcases (c 0) (c 1) (c 2) (c 3) (c 4) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hrefl 0 1 (by decide) fun y ↦ by
      fin_cases y <;> first | rfl | exact h1 | exact h1.symm | exact h2 | exact h2.symm
  · exact hrefl 1 0 (by decide) fun y ↦ by
      fin_cases y <;> first | rfl | exact h1 | exact h1.symm | exact h2 | exact h2.symm
  · exact hrefl 2 0 (by decide) fun y ↦ by
      fin_cases y <;> first | rfl | exact h1 | exact h1.symm | exact h2 | exact h2.symm
  · exact hrefl 3 0 (by decide) fun y ↦ by
      fin_cases y <;> first | rfl | exact h1 | exact h1.symm | exact h2 | exact h2.symm
  · exact hrefl 4 0 (by decide) fun y ↦ by
      fin_cases y <;> first | rfl | exact h1 | exact h1.symm | exact h2 | exact h2.symm

/-- For every `n ≥ 6`, the cycle graph $C_n$ (`SimpleGraph.cycleGraph n`) has distinguishing number
$D(C_n) = 2$. -/
theorem distinguishingNumber_cycleGraph_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    distinguishingNumber (SimpleGraph.cycleGraph n) = 2 := by
  have : NeZero n := ⟨by omega⟩
  have h1_val : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  refine le_antisymm ?_ ?_
  · rw [distinguishingNumber_le_iff, isDistinguishable_iff]
    let c : Fin n → Fin 2 := fun x ↦ if x.val = 0 ∨ x.val = 1 ∨ x.val = 3 then 1 else 0
    refine ⟨c, fun φ hφ ↦ ?_⟩
    let v₀ : Fin n := ⟨0, by omega⟩; let v₁ : Fin n := ⟨1, by omega⟩
    let v₃ : Fin n := ⟨3, by omega⟩
    have hv₀_eq : v₀ = 0 := rfl; have hv₁_eq : v₁ = 1 := Fin.ext h1_val.symm
    have hmem : ∀ x : Fin n, c x = 1 ↔ x = v₀ ∨ x = v₁ ∨ x = v₃ := fun x ↦ by
      dsimp only [c]; split_ifs with hp
      · simp only [true_iff, Fin.ext_iff, v₀, v₁, v₃]; exact hp
      · simp only [show (0 : Fin 2) ≠ 1 by decide, false_iff, Fin.ext_iff, v₀, v₁, v₃]; exact hp
    have hφ_mem : ∀ x : Fin n, x = v₀ ∨ x = v₁ ∨ x = v₃ → φ x = v₀ ∨ φ x = v₁ ∨ φ x = v₃ :=
      fun x hx ↦ (hmem (φ x)).mp ((congrFun hφ x).trans ((hmem x).mpr hx))
    have hadj01 : (cycleGraph n).Adj v₀ v₁ := by
      rw [hv₀_eq, hv₁_eq]; simpa using TauCeti.cycleGraph_adj_add_one (by omega) (0 : Fin n)
    have hnadj_val : ∀ x y : Fin n, x.val + 1 < n → y.val + 1 < n →
        x.val + 1 ≠ y.val → y.val + 1 ≠ x.val → ¬(cycleGraph n).Adj x y := by
      intro x y hx hy hxy hyx hadj
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h1 | h2
      · have hv := congrArg Fin.val h1; rw [Fin.val_add, h1_val, Nat.mod_eq_of_lt hx] at hv
        exact hxy hv.symm
      · have hv := congrArg Fin.val h2; rw [Fin.val_add, h1_val, Nat.mod_eq_of_lt hy] at hv
        exact hyx hv.symm
    have hnadj03 : ¬(cycleGraph n).Adj v₀ v₃ := hnadj_val v₀ v₃ (by dsimp [v₀]; omega)
      (by dsimp [v₃]; omega) (by dsimp [v₀, v₃]; omega) (by dsimp [v₀, v₃]; omega)
    have hnadj13 : ¬(cycleGraph n).Adj v₁ v₃ := hnadj_val v₁ v₃ (by dsimp [v₁]; omega)
      (by dsimp [v₃]; omega) (by dsimp [v₁, v₃]; omega) (by dsimp [v₁, v₃]; omega)
    have hno_adj3 : ∀ u : Fin n, (u = v₀ ∨ u = v₁) → (cycleGraph n).Adj (φ v₃) u → False := by
      intro u hu hadju
      have hc_pre : c (φ.symm u) = 1 := by
        have := congrFun hφ (φ.symm u); rw [Function.comp_apply, φ.apply_symm_apply] at this
        exact this.symm.trans ((hmem u).mpr (hu.elim Or.inl (Or.inr ∘ Or.inl)))
      have hadj3 : (cycleGraph n).Adj v₃ (φ.symm u) :=
        φ.map_adj_iff.mp (by rwa [φ.apply_symm_apply])
      rcases (hmem _).mp hc_pre with heq | heq | heq
      · rw [heq] at hadj3; exact hnadj03 hadj3.symm
      · rw [heq] at hadj3; exact hnadj13 hadj3.symm
      · rw [heq] at hadj3; exact (cycleGraph n).loopless.irrefl v₃ hadj3
    have hφ3 : φ v₃ = v₃ := (hφ_mem v₃ (Or.inr (Or.inr rfl))).elim
      (fun h0 ↦ False.elim (hno_adj3 v₁ (Or.inr rfl) (h0 ▸ hadj01)))
      (fun h ↦ h.elim (fun h1 ↦ False.elim (hno_adj3 v₀ (Or.inl rfl) (h1 ▸ hadj01.symm))) id)
    have hφ0 : φ v₀ = v₀ ∨ φ v₀ = v₁ := (hφ_mem v₀ (Or.inl rfl)).elim Or.inl fun h ↦
      h.elim Or.inr fun h3 ↦
        absurd (congrArg Fin.val (φ.injective (h3.trans hφ3.symm))) (by simp [v₀, v₃])
    have hφ1 : φ v₁ = v₀ ∨ φ v₁ = v₁ := (hφ_mem v₁ (Or.inr (Or.inl rfl))).elim Or.inl fun h ↦
      h.elim Or.inr fun h3 ↦
        absurd (congrArg Fin.val (φ.injective (h3.trans hφ3.symm))) (by simp [v₁, v₃])
    rcases hφ0 with hφ0 | hφ0
    · rcases hφ1 with hφ1 | hφ1
      · exact absurd (congrArg Fin.val (φ.injective (hφ0.trans hφ1.symm))) (by simp [v₀, v₁])
      · rw [hv₀_eq] at hφ0; rw [hv₁_eq] at hφ1
        exact cycleGraph_aut_eq_one_of_fix_zero_one_aux (by omega) hφ0 hφ1
    · exfalso; rcases aut_cycleGraph_eq_rot_or_refl (by omega) φ with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · have ha : a = 1 := by simpa [hv₀_eq, hv₁_eq] using hφ0
        subst ha; have hv := congrArg Fin.val hφ3
        rw [cycleGraphRotIso_apply, Fin.val_add, h1_val] at hv; dsimp only [v₃] at hv
        rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      · have ha : a = 1 := by simpa [hv₀_eq, hv₁_eq] using hφ0
        subst ha; rw [cycleGraphReflIso_apply] at hφ3
        have hv := congrArg Fin.val (sub_eq_iff_eq_add.mp hφ3).symm
        rw [Fin.val_add, h1_val] at hv; dsimp only [v₃] at hv
        rcases eq_or_lt_of_le hn with rfl | hgt
        · simp at hv
        · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  · have hge := one_le_distinguishingNumber (SimpleGraph.cycleGraph n)
    have hne1 : distinguishingNumber (SimpleGraph.cycleGraph n) ≠ 1 := by
      rw [ne_eq, distinguishingNumber_eq_one_iff, SimpleGraph.isAsymmetric_iff_forall_eq_one]
      intro hall; have hv := congrArg Fin.val (DFunLike.congr_fun (hall (cycleGraphRotIso n 1)) 0)
      rw [cycleGraphRotIso_apply, zero_add, h1_val, RelIso.coe_one, id_eq, Fin.val_zero] at hv
      omega
    omega

/-- Monotonicity bound $k^{\lfloor (n + 1) / 2 \rfloor} \le k^n$ for all `n, k : ℕ`. -/
theorem pow_div_le_pow_pathGraph (n k : ℕ) : k ^ ((n + 1) / 2) ≤ k ^ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rcases eq_or_ne k 0 with rfl | hk0
    · rw [zero_pow (by omega), zero_pow hn0]
    · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hk0) (by omega)

/-- Exact parity divisibility $2 \mid k^n - k^{\lfloor (n + 1) / 2 \rfloor}$ for all `n, k : ℕ`. -/
theorem two_dvd_pow_sub_pow_pathGraph (n k : ℕ) : 2 ∣ k ^ n - k ^ ((n + 1) / 2) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hle := pow_div_le_pow_pathGraph n k
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have hd1 : 2 ∣ (r + r) ^ n := by
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        rw [pow_succ']; exact ⟨r * (r + r) ^ n', by ring⟩
      have hd2 : 2 ∣ (r + r) ^ ((n + 1) / 2) := by
        obtain ⟨m', hm'⟩ : ∃ m', (n + 1) / 2 = m' + 1 := ⟨(n + 1) / 2 - 1, by omega⟩
        rw [hm', pow_succ']; exact ⟨r * (r + r) ^ m', by ring⟩
      exact Nat.dvd_sub hd1 hd2
    · obtain ⟨a, ha⟩ := Odd.pow (n := n) ⟨r, rfl⟩
      obtain ⟨b, hb⟩ := Odd.pow (n := (n + 1) / 2) ⟨r, rfl⟩
      rw [ha, hb]; refine ⟨a - b, ?_⟩; rw [ha, hb] at hle; omega

private lemma autCycleCount_pathGraphRevIso {n : ℕ} (hn : 1 ≤ n) :
    autCycleCount (TauCeti.pathGraphRevIso n) = (n + 1) / 2 := by
  have hinv : Function.Involutive (TauCeti.pathGraphRevIso n).toEquiv := fun x ↦ by
    change TauCeti.pathGraphRevIso n (TauCeti.pathGraphRevIso n x) = x; simp [Fin.rev_rev]
  have htwo := two_mul_permCycleCount_eq_card_add_card_fixed_of_involutive hinv
  rw [← autCycleCount_eq_permCycleCount, Fintype.card_fin] at htwo
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hempty : IsEmpty {x : Fin (2 * m) // (TauCeti.pathGraphRevIso (2 * m)).toEquiv x = x} :=
      ⟨fun ⟨x, hx⟩ ↦ by
        change TauCeti.pathGraphRevIso (2 * m) x = x at hx
        have hv := congrArg Fin.val hx
        rw [TauCeti.pathGraphRevIso_apply, Fin.val_rev] at hv; omega⟩
    rw [@Nat.card_of_isEmpty _ hempty] at htwo; omega
  · let _ : Unique {x : Fin (2 * m + 1) //
        (TauCeti.pathGraphRevIso (2 * m + 1)).toEquiv x = x} :=
      { default := ⟨⟨m, by omega⟩, Fin.ext <| by
          change (TauCeti.pathGraphRevIso (2 * m + 1) ⟨m, _⟩).val = (⟨m, _⟩ : Fin _).val
          rw [TauCeti.pathGraphRevIso_apply, Fin.val_rev]; dsimp only; omega⟩
        uniq := fun ⟨x, hx⟩ ↦ Subtype.ext <| Fin.ext <| by
          change TauCeti.pathGraphRevIso (2 * m + 1) x = x at hx
          have hv := congrArg Fin.val hx; rw [TauCeti.pathGraphRevIso_apply, Fin.val_rev] at hv
          dsimp only; omega }
    rw [Nat.card_unique] at htwo; omega

/-- Exact natural-number formula for $\Phi_k(P_n)$ (`2 ≤ n`):
$\Phi_k(P_n) = (k^n - k^{\lfloor (n + 1) / 2 \rfloor}) / 2$. -/
theorem distColoringOrbitCount_pathGraph_nat {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    distColoringOrbitCount (SimpleGraph.pathGraph n) k = (k ^ n - k ^ ((n + 1) / 2)) / 2 := by
  classical
  let G := SimpleGraph.pathGraph n; let rev := TauCeti.pathGraphRevIso n
  have hdist_iff : ∀ c : Fin n → Fin k, G.IsDistinguishingVertexColoring c ↔ ¬(c ∘ rev = c) :=
    fun c ↦ ⟨fun hc hp ↦ pathGraphRevIso_ne_one hn (hc rev hp), fun hnp φ hφ ↦
      (aut_pathGraph_eq_one_or_rev hn φ).elim id fun h ↦ absurd (by rwa [h] at hφ) hnp⟩
  have hpal_card : Nat.card {c : Fin n → Fin k // c ∘ rev = c} = k ^ ((n + 1) / 2) := by
    let ePal : {c : Fin n → Fin k // c ∘ rev = c} ≃
        (Quotient (Equiv.Perm.SameCycle.setoid rev.toEquiv) → Fin k) :=
      { toFun := fun c ↦ Quotient.lift c.1 ((comp_aut_eq_self_iff_sameCycle rev c.1).mp c.2)
        invFun := fun g ↦ ⟨fun x ↦ g (Quotient.mk _ x),
          (comp_aut_eq_self_iff_sameCycle rev _).mpr fun u v huv ↦ congrArg g (Quotient.sound huv)⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ funext (Quotient.ind fun _ ↦ rfl) }
    rw [Nat.card_congr ePal, Nat.card_fun, Nat.card_fin, ← autCycleCount_def,
      autCycleCount_pathGraphRevIso (by omega)]
  have hsum : Nat.card {c : Fin n → Fin k // G.IsDistinguishingVertexColoring c} +
      Nat.card {c : Fin n → Fin k // c ∘ rev = c} = k ^ n := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hdist_iff), add_comm, ← Nat.card_sum,
      Nat.card_congr (Equiv.sumCompl (fun c : Fin n → Fin k ↦ c ∘ rev = c)),
      Nat.card_fun, Nat.card_fin, Nat.card_fin]
  have hmul := card_aut_mul_distColoringOrbitCount G k
  rw [card_aut_pathGraph hn] at hmul; rw [hpal_card] at hsum
  have hle := pow_div_le_pow_pathGraph n k
  obtain ⟨m, hm⟩ := two_dvd_pow_sub_pow_pathGraph n k; dsimp only [G] at hsum hmul; omega

/-- Rational formula for $\Phi_k(P_n)$ (`2 ≤ n`):
$(\Phi_k(P_n) : \mathbb{Q}) = (k^n - k^{\lceil n / 2 \rceil}) / 2$. -/
theorem distColoringOrbitCount_pathGraph {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (distColoringOrbitCount (SimpleGraph.pathGraph n) k : ℚ) =
      ((k : ℚ) ^ n - (k : ℚ) ^ ⌈(n : ℚ) / 2⌉₊) / 2 := by
  rw [distColoringOrbitCount_pathGraph_nat hn k, natCeil_rat_div_two]
  obtain ⟨m, hm⟩ := two_dvd_pow_sub_pow_pathGraph n k
  rw [show (k ^ n - k ^ ((n + 1) / 2)) / 2 = m by omega]
  have hcast : ((k ^ n - k ^ ((n + 1) / 2) : ℕ) : ℚ) = (2 * m : ℕ) := by exact_mod_cast hm
  rw [Nat.cast_sub (pow_div_le_pow_pathGraph n k)] at hcast; push_cast at hcast ⊢; linarith

/-- On the 1-vertex path graph $P_1$, every coloring is distinguishing and $\Phi_k(P_1) = k$. -/
@[simp]
theorem distColoringOrbitCount_pathGraph_one (k : ℕ) :
    distColoringOrbitCount (SimpleGraph.pathGraph 1) k = k := by
  let _ : Unique (SimpleGraph.pathGraph 1 ≃g SimpleGraph.pathGraph 1) :=
    { default := 1, uniq := fun φ ↦ RelIso.ext fun _ ↦ Subsingleton.elim _ _ }
  have hmul := card_aut_mul_distColoringOrbitCount (SimpleGraph.pathGraph 1) k
  rw [Nat.card_unique, one_mul] at hmul; rw [hmul]
  simpa using Nat.card_congr
    ({ toFun := fun c : {c : Fin 1 → Fin k //
          (SimpleGraph.pathGraph 1).IsDistinguishingVertexColoring c} ↦ c.1 0
       invFun := fun y ↦ ⟨fun _ ↦ y, fun φ _ ↦ Subsingleton.elim φ 1⟩
       left_inv := fun c ↦ Subtype.ext (funext fun x ↦ by rw [Fin.eq_zero x])
       right_inv := fun _ ↦ rfl } : _ ≃ Fin k)

/-- At the boundary $n = 1$, for every `k ≥ 1`, $\Phi_k(P_1) = k$ disagrees with
$\frac{1}{2}(k^1 - k^{\lceil 1 / 2 \rceil}) = 0$. -/
theorem distColoringOrbitCount_pathGraph_one_rat_ne {k : ℕ} (hk : 1 ≤ k) :
    (distColoringOrbitCount (SimpleGraph.pathGraph 1) k : ℚ) ≠
      ((k : ℚ) ^ 1 - (k : ℚ) ^ ⌈(1 : ℚ) / 2⌉₊) / 2 := by
  rw [distColoringOrbitCount_pathGraph_one,
    show ⌈(1 : ℚ) / 2⌉₊ = 1 by simpa using natCeil_rat_div_two 1, sub_self, zero_div]
  exact Nat.cast_ne_zero.mpr (by omega)

/-- Exact natural-number distinguishing threshold of $P_m$ (`2 ≤ m`):
$\theta(P_m) = \lfloor (m + 1) / 2 \rfloor + 1$. -/
theorem distinguishingThreshold_pathGraph_nat {m : ℕ} (hm : 2 ≤ m) :
    distinguishingThreshold (SimpleGraph.pathGraph m) = (m + 1) / 2 + 1 := by
  rw [distinguishingThreshold_eq_sSup_autCycleCount_add_one]
  have hset : {α : SimpleGraph.pathGraph m ≃g SimpleGraph.pathGraph m | α ≠ 1} =
      {TauCeti.pathGraphRevIso m} := by
    ext α; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun hne ↦ (aut_pathGraph_eq_one_or_rev hm α).resolve_left hne,
      fun h ↦ h ▸ pathGraphRevIso_ne_one hm⟩
  rw [hset, Set.image_singleton, csSup_singleton, autCycleCount_pathGraphRevIso (by omega)]

/-- Ceiling-form distinguishing threshold of $P_m$ (`2 ≤ m`):
$\theta(P_m) = \lceil m / 2 \rceil + 1$. -/
theorem distinguishingThreshold_pathGraph {m : ℕ} (hm : 2 ≤ m) :
    distinguishingThreshold (SimpleGraph.pathGraph m) = ⌈(m : ℚ) / 2⌉₊ + 1 := by
  rw [natCeil_rat_div_two, distinguishingThreshold_pathGraph_nat hm]

private lemma cycleGraphReflIso_fix_iff {n : ℕ} [NeZero n] (a x : Fin n) :
    (cycleGraphReflIso n a).toEquiv x = x ↔ 2 * x.val = a.val ∨ 2 * x.val = a.val + n := by
  change a - x = x ↔ 2 * x.val = a.val ∨ 2 * x.val = a.val + n
  rw [sub_eq_iff_eq_add, eq_comm, Fin.ext_iff, Fin.val_add]
  have hx := x.isLt; have ha := a.isLt
  by_cases hlt : x.val + x.val < n
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private lemma autCycleCount_cycleGraphReflIso_zero {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    autCycleCount (cycleGraphReflIso n 0) = n / 2 + 1 := by
  have htwo := two_mul_permCycleCount_eq_card_add_card_fixed_of_involutive
    (σ := (cycleGraphReflIso n 0).toEquiv) fun x ↦ sub_sub_self 0 x
  rw [← autCycleCount_eq_permCycleCount, Fintype.card_fin] at htwo
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm2 : 2 ≤ m := by omega
    let eFix : Bool ≃ {x : Fin (2 * m) // (cycleGraphReflIso (2 * m) 0).toEquiv x = x} :=
      { toFun := fun b ↦ if b then ⟨⟨m, by omega⟩, (cycleGraphReflIso_fix_iff 0 _).mpr
            (Or.inr (by rw [Fin.val_zero, zero_add]))⟩
          else ⟨0, (cycleGraphReflIso_fix_iff 0 0).mpr (Or.inl (by simp))⟩
        invFun := fun x ↦ decide (x.1.val = m)
        left_inv := fun b ↦ by
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_zero, decide_eq_false_iff_not]; omega
          · simp
        right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| Fin.ext <| by
          have hx' := (cycleGraphReflIso_fix_iff 0 x).mp hx; rw [Fin.val_zero, zero_add] at hx'
          rcases hx' with hx0 | h2x
          · have hxm : ¬(x.val = m) := by omega
            simp only [decide_eq_true_eq, hxm, ↓reduceIte, Fin.val_zero]; omega
          · simp [show x.val = m by omega] }
    rw [← Nat.card_congr eFix, Nat.card_eq_fintype_card, Fintype.card_bool] at htwo; omega
  · let _ : Unique {x : Fin (2 * m + 1) // (cycleGraphReflIso (2 * m + 1) 0).toEquiv x = x} :=
      { default := ⟨0, (cycleGraphReflIso_fix_iff 0 0).mpr (Or.inl (by simp))⟩
        uniq := fun ⟨x, hx⟩ ↦ Subtype.ext <| Fin.ext <| by
          have hx' := (cycleGraphReflIso_fix_iff 0 x).mp hx
          rw [Fin.val_zero, zero_add] at hx'; dsimp only; rw [Fin.val_zero]; omega }
    rw [Nat.card_unique] at htwo; omega

private lemma autCycleCount_cycleGraph_le {n : ℕ} (hn : 3 ≤ n)
    {α : SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph n} (hα : α ≠ 1) :
    autCycleCount α ≤ n / 2 + 1 := by
  have : NeZero n := ⟨by omega⟩
  have hfix_le : Nat.card {x : Fin n // α.toEquiv x = x} ≤ 2 := by
    rcases aut_cycleGraph_eq_rot_or_refl hn α with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · have ha : a ≠ 0 := fun ha0 ↦ by subst ha0; exact hα (RelIso.ext fun x ↦ by simp)
      have hempty : IsEmpty {x : Fin n // (cycleGraphRotIso n a).toEquiv x = x} :=
        ⟨fun ⟨x, hx⟩ ↦ ha (by simpa using hx)⟩
      rw [@Nat.card_of_isEmpty _ hempty]; omega
    · let f : {x : Fin n // (cycleGraphReflIso n a).toEquiv x = x} → Bool :=
        fun x ↦ decide (2 * x.1.val = a.val)
      have hf_inj : Function.Injective f := by
        rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
        have h₁ := (cycleGraphReflIso_fix_iff a x₁).mp hx₁
        have h₂ := (cycleGraphReflIso_fix_iff a x₂).mp hx₂; dsimp only [f] at heq
        by_cases hb1 : 2 * x₁.val = a.val <;> by_cases hb2 : 2 * x₂.val = a.val
        · exact Subtype.ext (Fin.ext (by dsimp only; omega))
        · simp [hb1, hb2] at heq
        · simp [hb1, hb2] at heq
        · exact Subtype.ext (Fin.ext (by dsimp only; omega))
      simpa using Nat.card_le_card_of_injective f hf_inj
  have htwo := two_mul_permCycleCount_le_card_add_card_fixed α.toEquiv
  rw [← autCycleCount_eq_permCycleCount, Fintype.card_fin] at htwo; omega

/-- Exact natural-number distinguishing threshold of $C_n$ (`3 ≤ n`):
$\theta(C_n) = \lfloor n / 2 \rfloor + 2$. -/
theorem distinguishingThreshold_cycleGraph_nat {n : ℕ} (hn : 3 ≤ n) :
    distinguishingThreshold (SimpleGraph.cycleGraph n) = n / 2 + 2 := by
  have : NeZero n := ⟨by omega⟩
  rw [distinguishingThreshold_eq_sSup_autCycleCount_add_one]
  let ρ := cycleGraphReflIso n 0
  have hρ_ne : ρ ≠ 1 := fun h1 ↦ zero_sub_one_ne_one_fin hn (DFunLike.congr_fun h1 1)
  let S := autCycleCount '' {α : SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph n | α ≠ 1}
  have hbdd : BddAbove S :=
    ⟨n / 2 + 1, by rintro _ ⟨α, hα, rfl⟩; exact autCycleCount_cycleGraph_le hn hα⟩
  have hmem : autCycleCount ρ ∈ S := ⟨ρ, hρ_ne, rfl⟩
  have hsup : sSup S = n / 2 + 1 := le_antisymm
    (csSup_le ⟨_, hmem⟩ (by rintro _ ⟨α, hα, rfl⟩; exact autCycleCount_cycleGraph_le hn hα))
    (autCycleCount_cycleGraphReflIso_zero hn ▸ le_csSup hbdd hmem)
  change sSup S + 1 = n / 2 + 2; omega

/-- Floor-form distinguishing threshold of $C_n$ (`3 ≤ n`):
$\theta(C_n) = \lfloor n / 2 \rfloor + 2$. -/
theorem distinguishingThreshold_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    distinguishingThreshold (SimpleGraph.cycleGraph n) = ⌊(n : ℚ) / 2⌋₊ + 2 := by
  rw [natFloor_rat_div_two, distinguishingThreshold_cycleGraph_nat hn]

end Benchmarks

/-! ### 3. Thresholds of Factor-Preserving and Non-Isomorphic Prime Products -/

section PrimeProducts

private lemma permConjHom_factorAutHom {k : ℕ} {U : Fin k → Type*} (H : ∀ i, SimpleGraph (U i))
    (ψ : ∀ i, H i ≃g H i) (i : Fin k) :
    permConjHom (piBoxProdIsoFactorBoxQuotient H i).toEquiv (factorAutHom H ψ).toEquiv =
      permProdCongrHom (U i) (∀ j : {j : Fin k // j ≠ i}, U j.1) ((ψ i).toEquiv,
        (factorAutHom (fun j : {j : Fin k // j ≠ i} ↦ H j.1) (fun j ↦ ψ j.1)).toEquiv) :=
  Equiv.ext fun ⟨u, y⟩ ↦ Prod.ext
    (by change ψ i (insertQuotientCoord u y i) = ψ i u; simp)
    (funext fun ⟨j, hj⟩ ↦ by change ψ j (insertQuotientCoord u y j) = ψ j (y ⟨j, hj⟩); simp [hj])

private lemma exists_max_autCycleCount {V : Type*} [Finite V] {G : SimpleGraph V}
    (hθ : 2 ≤ distinguishingThreshold G) :
    ∃ β : G ≃g G, β ≠ 1 ∧ autCycleCount β = distinguishingThreshold G - 1 := by
  have hnot_asym : ¬G.IsAsymmetric := fun hasym ↦ by
    have := (distinguishingThreshold_eq_one_iff G).mpr hasym; omega
  have hex : ∃ α : G ≃g G, α ≠ 1 := by
    by_contra! hall; exact hnot_asym (G.isAsymmetric_iff_forall_eq_one.mpr hall)
  obtain ⟨α₀, hα₀⟩ := hex; cases nonempty_fintype V
  let S := autCycleCount '' {α : G ≃g G | α ≠ 1}
  have hbdd : BddAbove S := ⟨Fintype.card V, by rintro _ ⟨α, _, rfl⟩; exact autCycleCount_le_card α⟩
  obtain ⟨β, hβ, hsup⟩ := Nat.sSup_mem (s := S) ⟨autCycleCount α₀, ⟨α₀, hα₀, rfl⟩⟩ hbdd
  have hform := distinguishingThreshold_eq_sSup_autCycleCount_add_one G
  dsimp only [S] at hsup; exact ⟨β, hβ, by omega⟩

private lemma autCycleCount_factorAutHom_le {k : ℕ} {U : Fin k → Type*} [∀ j, Fintype (U j)]
    {H : ∀ j, SimpleGraph (U j)} {ψ : ∀ j, H j ≃g H j} {i : Fin k} (hi : ψ i ≠ 1) :
    autCycleCount (factorAutHom H ψ) ≤
      (distinguishingThreshold (H i) - 1) * Fintype.card (∀ j : {j : Fin k // j ≠ i}, U j.1) := by
  have hconj := permCycleCount_congr (piBoxProdIsoFactorBoxQuotient H i).toEquiv
    (factorAutHom H ψ).toEquiv
  rw [permConjHom_factorAutHom] at hconj
  have hle := permCycleCount_prodCongr_le (ψ i).toEquiv
    (factorAutHom (fun j : {j : Fin k // j ≠ i} ↦ H j.1) (fun j ↦ ψ j.1)).toEquiv
  have hlt := autCycleCount_lt_distinguishingThreshold hi
  rw [autCycleCount_eq_permCycleCount] at hlt ⊢; rw [← hconj]
  exact hle.trans (Nat.mul_le_mul_right _ (by omega))

private lemma exists_factorAutHom_autCycleCount_eq {k : ℕ} {U : Fin k → Type*}
    [∀ j, Fintype (U j)] [∀ j, Nonempty (U j)] (H : ∀ j, SimpleGraph (U j)) (i : Fin k)
    (hge : 2 ≤ distinguishingThreshold (H i)) :
    ∃ φ : SimpleGraph.piBoxProd H ≃g SimpleGraph.piBoxProd H, φ ≠ 1 ∧
      autCycleCount φ =
        (distinguishingThreshold (H i) - 1) * Fintype.card (∀ j : {j : Fin k // j ≠ i}, U j.1) := by
  classical
  obtain ⟨β, hβ, hβ_cyc⟩ := exists_max_autCycleCount hge
  let ψ : ∀ j : Fin k, H j ≃g H j := Function.update (1 : ∀ j, H j ≃g H j) i β
  let φ := factorAutHom H ψ
  have hφ_ne : φ ≠ 1 := fun h1 ↦ hβ <| by
    simpa [ψ] using congr_fun (factorAutHom_injective H (h1.trans (map_one _).symm)) i
  have hconj := permCycleCount_congr (piBoxProdIsoFactorBoxQuotient H i).toEquiv φ.toEquiv
  have hrest : (fun j : {j : Fin k // j ≠ i} ↦ ψ j.1) = 1 :=
    funext fun j ↦ Function.update_of_ne j.2 β (1 : ∀ l, H l ≃g H l)
  have hone : ((1 : SimpleGraph.piBoxProd (fun j : {j : Fin k // j ≠ i} ↦ H j.1) ≃g _)).toEquiv =
      (1 : Equiv.Perm (∀ j : {j : Fin k // j ≠ i}, U j.1)) :=
    Equiv.ext fun x ↦ by rw [RelIso.coe_fn_toEquiv, RelIso.coe_one, id_eq]; rfl
  rw [permConjHom_factorAutHom, hrest, map_one,
    show ψ i = β from Function.update_self i β (1 : ∀ l, H l ≃g H l), hone,
    permCycleCount_prodCongr_one, ← autCycleCount_eq_permCycleCount,
    ← autCycleCount_eq_permCycleCount, hβ_cyc] at hconj
  exact ⟨φ, hφ_ne, hconj.symm⟩

/-- General threshold formula for any indexed Cartesian product `SimpleGraph.piBoxProd H` of
nonempty finite graphs with `factorAutSubgroup H = ⊤`. -/
theorem distinguishingThreshold_piBoxProd_of_factorAutSubgroup_eq_top
    {k : ℕ} {U : Fin k → Type*} [∀ i, Fintype (U i)] [∀ i, Nonempty (U i)]
    {H : ∀ i, SimpleGraph (U i)} (htop : factorAutSubgroup H = ⊤) :
    distinguishingThreshold (SimpleGraph.piBoxProd H) =
      Finset.univ.sup (fun i : Fin k ↦
        (distinguishingThreshold (H i) - 1) *
          Fintype.card (∀ j : {j : Fin k // j ≠ i}, U j.1)) + 1 := by
  rw [distinguishingThreshold_eq_sSup_autCycleCount_add_one]
  let S := autCycleCount '' {φ : SimpleGraph.piBoxProd H ≃g SimpleGraph.piBoxProd H | φ ≠ 1}
  let f : Fin k → ℕ := fun i ↦
    (distinguishingThreshold (H i) - 1) * Fintype.card (∀ j : {j : Fin k // j ≠ i}, U j.1)
  have hbdd : BddAbove S :=
    ⟨Fintype.card (∀ i, U i), by rintro _ ⟨φ, _, rfl⟩; exact autCycleCount_le_card φ⟩
  suffices hsSup : sSup S = Finset.univ.sup f by rw [hsSup]
  refine le_antisymm ?_ (Finset.sup_le fun i _ ↦ ?_)
  · rcases Set.eq_empty_or_nonempty S with hemp | hne
    · rw [hemp, csSup_empty]; exact Nat.zero_le _
    · refine csSup_le hne ?_; rintro _ ⟨φ, hφ, rfl⟩
      obtain ⟨ψ, rfl⟩ := mem_factorAutSubgroup_iff.mp (htop ▸ Subgroup.mem_top φ)
      have hex_i : ∃ i : Fin k, ψ i ≠ 1 := by
        by_contra! hall; exact hφ ((congrArg (factorAutHom H) (funext hall)).trans (map_one _))
      obtain ⟨i, hi⟩ := hex_i
      exact (autCycleCount_factorAutHom_le hi).trans (Finset.le_sup (f := f) (Finset.mem_univ i))
  · rcases lt_or_ge (distinguishingThreshold (H i)) 2 with hlt2 | hge2
    · simp [f, show distinguishingThreshold (H i) - 1 = 0 by omega]
    · obtain ⟨φ, hφ_ne, hcyc⟩ := exists_factorAutHom_autCycleCount_eq H i hge2
      dsimp only [f]; rw [← hcyc]; exact le_csSup hbdd ⟨φ, hφ_ne, rfl⟩

/-- Distinguishing threshold of an indexed Cartesian product of pairwise non-isomorphic connected
Cartesian prime graphs. -/
theorem distinguishingThreshold_piBoxProd {k : ℕ} {V : Fin k → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (hconn : ∀ i, (G i).Connected)
    (hprime : ∀ i, IsCartesianPrime (G i))
    (hnoniso : Pairwise fun i j ↦ IsEmpty (G i ≃g G j)) :
    distinguishingThreshold (SimpleGraph.piBoxProd G) =
      Finset.univ.sup (fun i : Fin k ↦
        (distinguishingThreshold (G i) - 1) *
          Fintype.card (∀ j : {j : Fin k // j ≠ i}, V j.1)) + 1 := by
  have : ∀ i, Nonempty (V i) := fun i ↦ (hconn i).nonempty
  exact distinguishingThreshold_piBoxProd_of_factorAutSubgroup_eq_top
    (factorAutSubgroup_eq_top_of_pairwise_isEmpty_iso hconn hprime hnoniso)

private lemma le_sSup_boxProd_left {V W : Type*} [Finite V] [Fintype W] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (distinguishingThreshold G - 1) * Fintype.card W ≤
      sSup (autCycleCount '' {φ : G □ H ≃g G □ H | φ ≠ 1}) := by
  cases nonempty_fintype V
  rcases lt_or_ge (distinguishingThreshold G) 2 with hlt | hge
  · simp [show distinguishingThreshold G - 1 = 0 by omega]
  · obtain ⟨α, hα, hα_cyc⟩ := exists_max_autCycleCount hge
    let φ : G □ H ≃g G □ H := Iso.boxProdCongr α 1
    have hφ_ne : φ ≠ 1 := fun h1 ↦ hα (RelIso.ext fun v ↦
      congrArg Prod.fst (DFunLike.congr_fun h1 (v, Classical.arbitrary W)))
    have hbdd : BddAbove (autCycleCount '' {φ : G □ H ≃g G □ H | φ ≠ 1}) :=
      ⟨Fintype.card (V × W), by rintro _ ⟨ψ, _, rfl⟩; exact autCycleCount_le_card ψ⟩
    rw [← show autCycleCount φ = (distinguishingThreshold G - 1) * Fintype.card W by
      simp [φ, hα_cyc]]
    exact le_csSup hbdd ⟨φ, hφ_ne, rfl⟩

/-- Binary Cartesian product threshold formula for non-isomorphic connected Cartesian prime graphs
`G` and `H`. -/
theorem distinguishingThreshold_boxProd_of_isEmpty_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hpG : IsCartesianPrime G)
    (hH : H.Connected) (hpH : IsCartesianPrime H) (hiso : IsEmpty (G ≃g H)) :
    distinguishingThreshold (G □ H) =
      max ((distinguishingThreshold G - 1) * Fintype.card W)
        ((distinguishingThreshold H - 1) * Fintype.card V) + 1 := by
  have : Nonempty V := hG.nonempty; have : Nonempty W := hH.nonempty
  have hcomm_conj : ∀ (α : G ≃g G) (β : H ≃g H),
      autCycleCount (Iso.boxProdCongr α β) = autCycleCount (Iso.boxProdCongr β α) := fun α β ↦ by
    rw [← Iso.autCycleCount_conj (boxProdComm G H) (Iso.boxProdCongr α β)]
    exact congrArg autCycleCount (RelIso.ext fun ⟨_, _⟩ ↦ rfl)
  let S := autCycleCount '' {φ : G □ H ≃g G □ H | φ ≠ 1}
  have hle_right : (distinguishingThreshold H - 1) * Fintype.card V ≤ sSup S := by
    have h1 := Iso.distinguishingThreshold_eq (boxProdComm G H)
    rw [distinguishingThreshold_eq_sSup_autCycleCount_add_one,
      distinguishingThreshold_eq_sSup_autCycleCount_add_one] at h1
    dsimp only [S]
    exact (show sSup (autCycleCount '' {φ : H □ G ≃g H □ G | φ ≠ 1}) =
      sSup (autCycleCount '' {φ : G □ H ≃g G □ H | φ ≠ 1}) by omega) ▸ le_sSup_boxProd_left H G
  rw [distinguishingThreshold_eq_sSup_autCycleCount_add_one]
  suffices hsSup : sSup S = max ((distinguishingThreshold G - 1) * Fintype.card W)
      ((distinguishingThreshold H - 1) * Fintype.card V) by change sSup S + 1 = _; rw [hsSup]
  refine le_antisymm ?_ (max_le (le_sSup_boxProd_left G H) hle_right)
  rcases Set.eq_empty_or_nonempty S with hemp | hne
  · rw [hemp, csSup_empty]; exact Nat.zero_le _
  · refine csSup_le hne ?_; rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨α, β, rfl⟩ := aut_boxProd_of_isEmpty_iso hG hpG hH hpH hiso φ
    by_cases hα : α = 1
    · subst hα
      have hβ : β ≠ 1 := fun hβ1 ↦ by subst hβ1; exact hφ (RelIso.ext fun ⟨_, _⟩ ↦ rfl)
      rw [hcomm_conj]
      exact (autCycleCount_boxProdCongr_le β 1).trans ((Nat.mul_le_mul_right _
        (by have := autCycleCount_lt_distinguishingThreshold hβ; omega)).trans (le_max_right _ _))
    · exact (autCycleCount_boxProdCongr_le α β).trans ((Nat.mul_le_mul_right _
        (by have := autCycleCount_lt_distinguishingThreshold hα; omega)).trans (le_max_left _ _))

end PrimeProducts

/-! ### 4. Distinguishing Threshold of Cartesian Powers of Prime Graphs -/

section CartesianPowers

/-- For every `t : ℕ` and `k ≥ 2`, the product $t^{k - 1} (t + 1)$ is even. -/
theorem two_dvd_card_pow_mul_succ {t k : ℕ} (hk : 2 ≤ k) : 2 ∣ t ^ (k - 1) * (t + 1) := by
  rcases Nat.even_or_odd t with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · obtain ⟨k', hk'⟩ : ∃ k', k - 1 = k' + 1 := ⟨k - 2, by omega⟩
    rw [hk', pow_succ']; exact ⟨m * (m + m) ^ k' * (m + m + 1), by ring⟩
  · exact ⟨(2 * m + 1) ^ (k - 1) * (m + 1), by ring⟩

private lemma card_subtype_ne_fin {k : ℕ} (i : Fin k) :
    Fintype.card {j : Fin k // j ≠ i} = k - 1 := by
  classical
  have hi := i.isLt
  have hsum := Fintype.card_congr (Equiv.sumCompl (fun j : Fin k ↦ j = i))
  rw [Fintype.card_sum, Fintype.card_unique, Fintype.card_fin] at hsum
  change 1 + Fintype.card {j : Fin k // j ≠ i} = k at hsum; omega

private lemma autCycleCount_boxPower_perm_ne_one_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {k : ℕ} (hk : 2 ≤ k) {π : Equiv.Perm (Fin k)} (hπ : π ≠ 1)
    (ψ : Fin k → (G ≃g G)) :
    autCycleCount (boxPowerAutOfPerm π ψ) ≤
      Fintype.card V ^ (k - 1) * (Fintype.card V + 1) / 2 := by
  classical
  have : Nonempty V := hconn.nonempty
  let t := Fintype.card V; have ht_pos : 1 ≤ t := Fintype.card_pos
  have hex_i : ∃ i₀ : Fin k, π i₀ ≠ i₀ := by by_contra! hall; exact hπ (Equiv.ext hall)
  obtain ⟨i₀, hi₀⟩ := hex_i
  let p : Fin k → Prop := fun j ↦ π.SameCycle i₀ j
  let C := {j : Fin k // p j}; let C' := {j : Fin k // ¬p j}; let L := Fintype.card C
  have hp_apply : ∀ j : Fin k, p (π j) ↔ p j := fun _ ↦ Equiv.Perm.sameCycle_apply_right
  have hp_symm : ∀ j : Fin k, p (π.symm j) ↔ p j := fun j ↦ by
    simpa using (hp_apply (π.symm j)).symm
  have hL_ge2 : 2 ≤ L := by
    have : Nontrivial C :=
      ⟨⟨⟨i₀, .rfl⟩, ⟨π i₀, (hp_apply i₀).mpr .rfl⟩, fun h ↦ hi₀ (congrArg Subtype.val h).symm⟩⟩
    exact Fintype.one_lt_card
  have hcard_sum : L + Fintype.card C' = k := by
    simpa [L, C, C', Fintype.card_sum] using Fintype.card_congr (Equiv.sumCompl p)
  have hL_le : L ≤ k := by omega
  have hC'_card : Fintype.card C' = k - L := by omega
  let eSplit : (Fin k → V) ≃ (C → V) × (C' → V) :=
    { toFun := fun x ↦ (fun j ↦ x j.1, fun j ↦ x j.1)
      invFun := fun y i ↦ if hi : p i then y.1 ⟨i, hi⟩ else y.2 ⟨i, hi⟩
      left_inv := fun x ↦ funext fun i ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨u, w⟩ ↦ Prod.ext
        (funext fun ⟨i, hi⟩ ↦ dite_eq_left hi) (funext fun ⟨i, hi⟩ ↦ dite_eq_right hi) }
  let σC : Equiv.Perm (C → V) :=
    { toFun := fun u j ↦ ψ j.1 (u ⟨π j.1, (hp_apply j.1).mpr j.2⟩)
      invFun := fun u j ↦ (ψ (π.symm j.1)).symm (u ⟨π.symm j.1, (hp_symm j.1).mpr j.2⟩)
      left_inv := fun u ↦ funext fun ⟨j, _⟩ ↦ by simp
      right_inv := fun u ↦ funext fun ⟨j, _⟩ ↦ by simp }
  let σC' : Equiv.Perm (C' → V) :=
    { toFun := fun w j ↦ ψ j.1 (w ⟨π j.1, mt (hp_apply j.1).mp j.2⟩)
      invFun := fun w j ↦ (ψ (π.symm j.1)).symm (w ⟨π.symm j.1, mt (hp_symm j.1).mp j.2⟩)
      left_inv := fun w ↦ funext fun ⟨j, _⟩ ↦ by simp
      right_inv := fun w ↦ funext fun ⟨j, _⟩ ↦ by simp }
  have hconj : permConjHom eSplit (boxPowerAutOfPerm π ψ).toEquiv =
      permProdCongrHom (C → V) (C' → V) (σC, σC') := by
    ext ⟨u, w⟩ ⟨j, hj⟩
    · change ψ j (if h : p (π j) then u ⟨π j, h⟩ else w ⟨π j, h⟩) = ψ j (u ⟨π j, _⟩)
      rw [dite_eq_left ((hp_apply j).mpr hj)]
    · change ψ j (if h : p (π j) then u ⟨π j, h⟩ else w ⟨π j, h⟩) = ψ j (w ⟨π j, _⟩)
      rw [dite_eq_right (mt (hp_apply j).mp hj)]
  have hfix_le : Nat.card {u : C → V // σC u = u} ≤ t := by
    let eval₀ : {u : C → V // σC u = u} → V := fun u ↦ u.1 ⟨i₀, .rfl⟩
    have hinj : Function.Injective eval₀ := by
      rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ h0
      have hiter : ∀ (m : ℕ) (hm : p ((π ^ m) i₀)),
          u₁ ⟨(π ^ m) i₀, hm⟩ = u₂ ⟨(π ^ m) i₀, hm⟩ := fun m ↦ by
        induction m with
        | zero => exact fun _ ↦ h0
        | succ m ih =>
          intro hm; have hm0 : p ((π ^ m) i₀) := (hp_apply _).mp (by rwa [pow_succ'] at hm)
          have heq1 := congr_fun hu₁ ⟨(π ^ m) i₀, hm0⟩; have heq2 := congr_fun hu₂ ⟨(π ^ m) i₀, hm0⟩
          change ψ ((π ^ m) i₀) (u₁ ⟨π ((π ^ m) i₀), _⟩) = u₁ ⟨(π ^ m) i₀, hm0⟩ at heq1
          change ψ ((π ^ m) i₀) (u₂ ⟨π ((π ^ m) i₀), _⟩) = u₂ ⟨(π ^ m) i₀, hm0⟩ at heq2
          simpa [pow_succ'] using (ψ ((π ^ m) i₀)).injective ((heq1.trans (ih hm0)).trans heq2.symm)
      ext ⟨j, hj⟩; obtain ⟨m, rfl⟩ := hj.exists_nat_pow_eq; exact hiter m hj
    simpa [t] using Nat.card_le_card_of_injective eval₀ hinj
  have h2C : 2 * permCycleCount σC ≤ t ^ L + t := by
    have h := two_mul_permCycleCount_le_card_add_card_fixed σC
    rw [Fintype.card_fun] at h; exact h.trans (Nat.add_le_add_left hfix_le _)
  have hprod : autCycleCount (boxPowerAutOfPerm π ψ) ≤ permCycleCount σC * t ^ (k - L) := by
    rw [autCycleCount_eq_permCycleCount, ← permCycleCount_congr eSplit, hconj]
    simpa [t, hC'_card] using permCycleCount_prodCongr_le σC σC'
  have hk_pow : t ^ k = t ^ (k - 1) * t := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hmul2 : 2 * autCycleCount (boxPowerAutOfPerm π ψ) ≤ t ^ (k - 1) * (t + 1) := by
    calc 2 * autCycleCount (boxPowerAutOfPerm π ψ)
        ≤ 2 * (permCycleCount σC * t ^ (k - L)) := Nat.mul_le_mul_left 2 hprod
      _ = (2 * permCycleCount σC) * t ^ (k - L) := by ring
      _ ≤ (t ^ L + t) * t ^ (k - L) := Nat.mul_le_mul_right _ h2C
      _ = t ^ L * t ^ (k - L) + t ^ 1 * t ^ (k - L) := by rw [pow_one, add_mul]
      _ = t ^ k + t ^ (k - L + 1) := by
          rw [← pow_add, ← pow_add, Nat.add_sub_of_le hL_le, add_comm 1 (k - L)]
      _ ≤ t ^ k + t ^ (k - 1) := Nat.add_le_add_left (Nat.pow_le_pow_right ht_pos (by omega)) _
      _ = t ^ (k - 1) * (t + 1) := by rw [hk_pow]; ring
  dsimp only [t] at hmul2; omega

private lemma autCycleCount_boxPower_swap_zero_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hk : 2 ≤ k) :
    autCycleCount
      (boxPowerAutOfPerm (G := G) (Equiv.swap (⟨0, by omega⟩ : Fin k) ⟨1, by omega⟩) 1) =
      Fintype.card V ^ (k - 1) * (Fintype.card V + 1) / 2 := by
  classical
  let i₀ : Fin k := ⟨0, by omega⟩; let i₁ : Fin k := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁]
  let φ : SimpleGraph.boxPower k G ≃g SimpleGraph.boxPower k G :=
    boxPowerAutOfPerm (Equiv.swap i₀ i₁) 1
  have hinv : Function.Involutive φ.toEquiv := fun x ↦ funext fun j ↦ by
    change x (Equiv.swap i₀ i₁ (Equiv.swap i₀ i₁ j)) = x j; simp
  have hfix_iff : ∀ x : Fin k → V, φ.toEquiv x = x ↔ x i₀ = x i₁ := fun x ↦
    ⟨fun hx ↦ by simpa [φ, Equiv.swap_apply_left] using (congr_fun hx i₀).symm,
     fun h01 ↦ funext fun j ↦ by
      change x (Equiv.swap i₀ i₁ j) = x j
      rcases eq_or_ne j i₀ with rfl | hj0
      · rw [Equiv.swap_apply_left, h01]
      · rcases eq_or_ne j i₁ with rfl | hj1
        · rw [Equiv.swap_apply_right, h01]
        · rw [Equiv.swap_apply_of_ne_of_ne hj0 hj1]⟩
  let eFix : {x : Fin k → V // φ.toEquiv x = x} ≃ ({j : Fin k // j ≠ i₀} → V) :=
    { toFun := fun x j ↦ x.1 j.1
      invFun := fun y ↦ ⟨fun j ↦ if hj : j = i₀ then y ⟨i₁, hne.symm⟩ else y ⟨j, hj⟩,
        (hfix_iff _).mpr (by simp [hne.symm])⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| funext fun j ↦ by
        by_cases hj : j = i₀
        · subst hj; simp [(hfix_iff x).mp hx]
        · simp [hj]
      right_inv := fun y ↦ funext fun ⟨j, hj⟩ ↦ dite_eq_right hj }
  have htwo := two_mul_permCycleCount_eq_card_add_card_fixed_of_involutive hinv
  rw [← autCycleCount_eq_permCycleCount, Fintype.card_fun, Fintype.card_fin, Nat.card_congr eFix,
    Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_subtype_ne_fin i₀]
    at htwo
  have hrhs : Fintype.card V ^ k + Fintype.card V ^ (k - 1) =
      Fintype.card V ^ (k - 1) * (Fintype.card V + 1) := by
    rw [show Fintype.card V ^ k = Fintype.card V ^ (k - 1) * Fintype.card V by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]]; ring
  obtain ⟨m, hm⟩ := two_dvd_card_pow_mul_succ (t := Fintype.card V) hk
  rw [hrhs, hm] at htwo; rw [hm]; dsimp only [φ, i₀, i₁] at htwo; omega

/-- Exact natural-number distinguishing threshold of $G^k$ (`2 ≤ k`) for a connected Cartesian
prime graph `G`: $\theta(G^k) = \max(|V|^{k-1}(|V| + 1) / 2,\; |V|^{k-1}(\theta(G) - 1)) + 1$. -/
theorem distinguishingThreshold_boxPower {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hprime : IsCartesianPrime G) {k : ℕ} (hk : 2 ≤ k) :
    distinguishingThreshold (SimpleGraph.boxPower k G) =
      max (Fintype.card V ^ (k - 1) * (Fintype.card V + 1) / 2)
        (Fintype.card V ^ (k - 1) * (distinguishingThreshold G - 1)) + 1 := by
  classical
  have : Nonempty V := hconn.nonempty; let t := Fintype.card V
  rw [distinguishingThreshold_eq_sSup_autCycleCount_add_one]
  let S := autCycleCount '' {φ : SimpleGraph.boxPower k G ≃g SimpleGraph.boxPower k G | φ ≠ 1}
  have hbdd : BddAbove S :=
    ⟨Fintype.card (Fin k → V), by rintro _ ⟨φ, _, rfl⟩; exact autCycleCount_le_card φ⟩
  let i₀ : Fin k := ⟨0, by omega⟩; let i₁ : Fin k := ⟨1, by omega⟩
  let φ_swap : SimpleGraph.boxPower k G ≃g SimpleGraph.boxPower k G :=
    boxPowerAutOfPerm (Equiv.swap i₀ i₁) 1
  have hswap_ne : φ_swap ≠ 1 := by
    obtain ⟨a, b, hab⟩ := hprime.nontrivial; intro h1
    have hx := congr_fun (DFunLike.congr_fun h1 (Function.update (fun _ ↦ a) i₀ b)) i₁
    have hne01 : i₁ ≠ i₀ := by simp [i₀, i₁]
    simp only [φ_swap, boxPowerAutOfPerm_apply, RelIso.coe_one, id_eq, Equiv.swap_apply_right,
      Function.update_self, Function.update_of_ne hne01] at hx
    exact hab hx.symm
  have hcard_rem : ∀ i : Fin k, Fintype.card (∀ _ : {j : Fin k // j ≠ i}, V) = t ^ (k - 1) :=
    fun i ↦ by rw [Fintype.card_fun, card_subtype_ne_fin i]
  suffices hsSup : sSup S =
      max (t ^ (k - 1) * (t + 1) / 2) (t ^ (k - 1) * (distinguishingThreshold G - 1)) by rw [hsSup]
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine csSup_le ⟨_, ⟨φ_swap, hswap_ne, rfl⟩⟩ ?_; rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨⟨π, ψ⟩, hφ_eq⟩ := (boxPowerAutEquiv hconn hprime).surjective φ
    dsimp only [boxPowerAutEquiv_apply] at hφ_eq; subst hφ_eq
    by_cases hπ : π = 1
    · subst hπ
      have hfac : boxPowerAutOfPerm 1 ψ = factorAutHom (fun _ : Fin k ↦ G) ψ :=
        RelIso.ext fun _ ↦ rfl
      have hex_i : ∃ i : Fin k, ψ i ≠ 1 := by
        by_contra! hall; exact hφ (hfac.trans ((congrArg _ (funext hall)).trans (map_one _)))
      obtain ⟨i, hi⟩ := hex_i; rw [hfac]
      have hle_i := autCycleCount_factorAutHom_le (H := fun _ : Fin k ↦ G) hi
      rw [hcard_rem i, mul_comm] at hle_i; exact hle_i.trans (le_max_right _ _)
    · exact (autCycleCount_boxPower_perm_ne_one_le hconn hk hπ ψ).trans (le_max_left _ _)
  · exact (autCycleCount_boxPower_swap_zero_one G hk) ▸ le_csSup hbdd ⟨φ_swap, hswap_ne, rfl⟩
  · rcases lt_or_ge (distinguishingThreshold G) 2 with hlt | hge
    · simp [show distinguishingThreshold G - 1 = 0 by omega]
    · obtain ⟨φ, hφ_ne, hcyc⟩ := exists_factorAutHom_autCycleCount_eq (fun _ : Fin k ↦ G) i₀ hge
      rw [hcard_rem i₀, mul_comm] at hcyc; rw [← hcyc]; exact le_csSup hbdd ⟨φ, hφ_ne, rfl⟩

/-- Rational distinguishing threshold of $G^k$ (`2 ≤ k`) for connected Cartesian prime `G`:
$(\theta(G^k) : \mathbb{Q}) = |V|^{k-1} \cdot \max((|V| + 1) / 2,\; \theta(G) - 1) + 1$. -/
theorem distinguishingThreshold_boxPower_rat {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hprime : IsCartesianPrime G) {k : ℕ} (hk : 2 ≤ k) :
    (distinguishingThreshold (SimpleGraph.boxPower k G) : ℚ) =
      (Fintype.card V : ℚ) ^ (k - 1) *
        max (((Fintype.card V : ℚ) + 1) / 2) ((distinguishingThreshold G : ℚ) - 1) + 1 := by
  rw [distinguishingThreshold_boxPower hconn hprime hk]
  have h1le : 1 ≤ distinguishingThreshold G := one_le_distinguishingThreshold G
  obtain ⟨m, hm⟩ := two_dvd_card_pow_mul_succ (t := Fintype.card V) hk
  have hdiv_nat : Fintype.card V ^ (k - 1) * (Fintype.card V + 1) / 2 = m := by omega
  have hdiv_rat : (m : ℚ) = (Fintype.card V : ℚ) ^ (k - 1) * (((Fintype.card V : ℚ) + 1) / 2) := by
    have hcast : ((Fintype.card V ^ (k - 1) * (Fintype.card V + 1) : ℕ) : ℚ) = (2 * m : ℕ) := by
      exact_mod_cast hm
    push_cast at hcast; linarith
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_max, hdiv_nat, hdiv_rat, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub h1le, Nat.cast_one, ← mul_max_of_nonneg _ _ (by positivity)]

/-- Binary Cartesian square specialization (`G □ G`) in `ℕ` for connected Cartesian prime `G`. -/
theorem distinguishingThreshold_boxProd_self {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hprime : IsCartesianPrime G) :
    distinguishingThreshold (G □ G) =
      max (Fintype.card V * (Fintype.card V + 1) / 2)
        (Fintype.card V * (distinguishingThreshold G - 1)) + 1 := by
  rw [← Iso.distinguishingThreshold_eq (boxPowerTwoIso G),
    distinguishingThreshold_boxPower hconn hprime le_rfl]; simp

/-- Binary Cartesian square specialization (`G □ G`) in `ℚ` for connected Cartesian prime `G`. -/
theorem distinguishingThreshold_boxProd_self_rat {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hprime : IsCartesianPrime G) :
    (distinguishingThreshold (G □ G) : ℚ) =
      (Fintype.card V : ℚ) *
        max (((Fintype.card V : ℚ) + 1) / 2) ((distinguishingThreshold G : ℚ) - 1) + 1 := by
  rw [← Iso.distinguishingThreshold_eq (boxPowerTwoIso G),
    distinguishingThreshold_boxPower_rat hconn hprime le_rfl]; simp

end CartesianPowers

/-! ### 5. General Mixed Cartesian Prime Powers, Counterexamples, and Non-Vacuity Witness -/

section MixedPowers

private def curryBoxPowerPiBoxProdIso {k : ℕ} {V : Fin k → Type*} (G : ∀ i, SimpleGraph (V i))
    (t : Fin k → ℕ) :
    SimpleGraph.piBoxProd (fun i : Fin k ↦ SimpleGraph.boxPower (t i) (G i)) ≃g
      SimpleGraph.piBoxProd (fun p : Σ i : Fin k, Fin (t i) ↦ G p.1) where
  toFun x p := x p.1 p.2
  invFun z i s := z ⟨i, s⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {x₁ x₂} := by
    simp only [Equiv.coe_fn_mk, piBoxProd_adj, boxPower_adj]
    refine ⟨fun ⟨⟨i, s⟩, hadj, heq⟩ ↦
      ⟨i, ⟨s, hadj, fun s' hs' ↦ heq ⟨i, s'⟩ (fun h ↦ hs' (eq_of_heq (Sigma.mk.inj h).2))⟩,
       fun j hj ↦ funext fun s' ↦ heq ⟨j, s'⟩ (fun h ↦ hj (congrArg Sigma.fst h))⟩, ?_⟩
    rintro ⟨i, ⟨s, hadj, hs⟩, hij⟩; refine ⟨⟨i, s⟩, hadj, fun ⟨j, s'⟩ hne ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; exact hs s' fun hss ↦ hne (congrArg (Sigma.mk j) hss)
    · exact congr_fun (hij j hji) s'

private def reindexPiBoxProdIso {α β : Type} (e : β ≃ α) {U : α → Type*}
    (F : ∀ a, SimpleGraph (U a)) :
    SimpleGraph.piBoxProd F ≃g SimpleGraph.piBoxProd (fun b : β ↦ F (e b)) where
  toEquiv := Equiv.piCongrLeft' U e.symm
  map_rel_iff' {z₁ z₂} := by
    simp only [piBoxProd_adj]
    change (∃ b : β, (F (e b)).Adj (z₁ (e b)) (z₂ (e b)) ∧
        ∀ b' : β, b' ≠ b → z₁ (e b') = z₂ (e b')) ↔
      ∃ a : α, (F a).Adj (z₁ a) (z₂ a) ∧ ∀ a' : α, a' ≠ a → z₁ a' = z₂ a'
    refine ⟨fun ⟨b, hb, heq⟩ ↦ ⟨e b, hb, fun a ha ↦ ?_⟩, fun ⟨a, ha, heq⟩ ↦ ?_⟩
    · obtain ⟨b', rfl⟩ := e.surjective a; exact heq b' (fun h ↦ ha (congrArg e h))
    · obtain ⟨b, rfl⟩ := e.surjective a; exact ⟨b, ha, fun b' hb' ↦ heq (e b') (e.injective.ne hb')⟩

/-- For pairwise non-isomorphic connected Cartesian prime graphs `G i`, every automorphism of
$\square_{i=1}^k G_i^{t_i}$ preserves each prime-power factor `SimpleGraph.boxPower (t i) (G i)`. -/
theorem factorAutSubgroup_piBoxProd_boxPower_eq_top {k : ℕ} {V : Fin k → Type*}
    {G : ∀ i, SimpleGraph (V i)} (hconn : ∀ i, (G i).Connected)
    (hprime : ∀ i, IsCartesianPrime (G i))
    (hnoniso : Pairwise fun i j ↦ IsEmpty (G i ≃g G j)) (t : Fin k → ℕ) :
    factorAutSubgroup (fun i : Fin k ↦ SimpleGraph.boxPower (t i) (G i)) = ⊤ := by
  classical
  let H : ∀ i : Fin k, SimpleGraph (Fin (t i) → V i) := fun i ↦ SimpleGraph.boxPower (t i) (G i)
  let Idx := Σ i : Fin k, Fin (t i); let M := Fintype.card Idx
  let eIdx : Fin M ≃ Idx := (Fintype.equivFin Idx).symm
  let eFlat : SimpleGraph.piBoxProd H ≃g SimpleGraph.piBoxProd (fun r : Fin M ↦ G (eIdx r).1) :=
    (curryBoxPowerPiBoxProdIso G t).trans (reindexPiBoxProdIso eIdx (fun p : Idx ↦ G p.1))
  have hFlat_apply : ∀ (x : ∀ i, Fin (t i) → V i) (r : Fin M),
      eFlat x r = x (eIdx r).1 (eIdx r).2 := fun x r ↦ by
    dsimp only [eFlat, RelIso.trans_apply]
    change Equiv.piCongrLeft' (fun p : Idx ↦ V p.1) eIdx.symm (fun p : Idx ↦ x p.1 p.2) r =
      x (eIdx r).1 (eIdx r).2; simp
  have hlocal : ∀ (φ : SimpleGraph.piBoxProd H ≃g SimpleGraph.piBoxProd H)
      (x₁ x₂ : ∀ j, Fin (t j) → V j) (i : Fin k), x₁ i = x₂ i → φ x₁ i = φ x₂ i := by
    intro φ x₁ x₂ i hxi
    obtain ⟨π, ψ, hψ⟩ := aut_piBoxProd_decomposition (fun r ↦ hconn (eIdx r).1)
      (fun r ↦ hprime (eIdx r).1) ((eFlat.symm.trans φ).trans eFlat)
    have hπ_fst : ∀ r : Fin M, (eIdx (π r)).1 = (eIdx r).1 := fun r ↦ by
      by_contra hne; exact (hnoniso hne).false (ψ r)
    ext s; let r : Fin M := eIdx.symm ⟨i, s⟩
    have hr : eIdx r = ⟨i, s⟩ := eIdx.apply_symm_apply ⟨i, s⟩
    have hr_fst : (eIdx (π r)).1 = i := (hπ_fst r).trans (congrArg Sigma.fst hr)
    have hflat_eq : eFlat (φ x₁) r = eFlat (φ x₂) r := by
      have h1 : eFlat (φ x₁) r = ψ r (eFlat x₁ (π r)) := by simpa using hψ (eFlat x₁) r
      have h2 : eFlat (φ x₂) r = ψ r (eFlat x₂ (π r)) := by simpa using hψ (eFlat x₂) r
      rw [h1, h2, hFlat_apply, hFlat_apply]; congr 1
      exact congr_fun (by rw [hr_fst]; exact hxi : x₁ (eIdx (π r)).1 = x₂ (eIdx (π r)).1) _
    rw [hFlat_apply, hFlat_apply] at hflat_eq
    have hsig : (⟨(eIdx r).1, (φ x₁) (eIdx r).1 (eIdx r).2⟩ : Σ j, V j) =
        ⟨(eIdx r).1, (φ x₂) (eIdx r).1 (eIdx r).2⟩ := congrArg (Sigma.mk (eIdx r).1) hflat_eq
    rw [hr] at hsig; exact eq_of_heq (Sigma.mk.inj hsig).2
  rw [Subgroup.eq_top_iff']; intro φ
  let x₀ : ∀ j : Fin k, Fin (t j) → V j := fun j _ ↦ Classical.choice (hconn j).nonempty
  let ψH : ∀ i : Fin k, H i ≃g H i := fun i ↦
    { toFun := fun u ↦ φ (Function.update x₀ i u) i
      invFun := fun u ↦ φ.symm (Function.update x₀ i u) i
      left_inv := fun u ↦ by
        dsimp only; rw [hlocal φ.symm _ _ i (Function.update_self i _ x₀), φ.symm_apply_apply,
          Function.update_self]
      right_inv := fun u ↦ by
        dsimp only; rw [hlocal φ _ _ i (Function.update_self i _ x₀), φ.apply_symm_apply,
          Function.update_self]
      map_rel_iff' := fun {u₁ u₂} ↦ by
        dsimp only [Equiv.coe_fn_mk]
        let z₁ := Function.update x₀ i u₁; let z₂ := Function.update x₀ i u₂
        have hupd_ne : ∀ j, j ≠ i → z₁ j = z₂ j := fun j hj ↦
          (Function.update_of_ne hj u₁ x₀).trans (Function.update_of_ne hj u₂ x₀).symm
        refine ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩
        · have hp : (SimpleGraph.piBoxProd H).Adj (φ z₁) (φ z₂) :=
            ⟨i, hadj, fun j hj ↦ hlocal φ z₁ z₂ j (hupd_ne j hj)⟩
          obtain ⟨j, hj_adj, _⟩ := piBoxProd_adj.mp (φ.map_adj_iff.mp hp)
          by_cases hji : j = i
          · subst hji; rwa [show z₁ j = u₁ from Function.update_self j u₁ x₀,
              show z₂ j = u₂ from Function.update_self j u₂ x₀] at hj_adj
          · exact False.elim (hj_adj.ne (hupd_ne j hji))
        · have hp : (SimpleGraph.piBoxProd H).Adj z₁ z₂ :=
            ⟨i, by rwa [show z₁ i = u₁ from Function.update_self i u₁ x₀,
              show z₂ i = u₂ from Function.update_self i u₂ x₀], hupd_ne⟩
          obtain ⟨j, hj_adj, _⟩ := piBoxProd_adj.mp (φ.map_adj_iff.mpr hp)
          by_cases hji : j = i
          · subst hji; exact hj_adj
          · exact False.elim (hj_adj.ne (hlocal φ z₁ z₂ j (hupd_ne j hji))) }
  exact mem_factorAutSubgroup_iff_forall.mpr
    ⟨ψH, fun x i ↦ hlocal φ x (Function.update x₀ i (x i)) i (Function.update_self i (x i) x₀).symm⟩

/-- Exact vertex-count divisibility $|G_i^{t_i}| \mid |\square_{j=1}^k G_j^{t_j}|$ for finite
vertex sets `V j`. -/
theorem card_boxPower_dvd_card_piBoxProd_boxPower {k : ℕ} {V : Fin k → Type*}
    [∀ j, Fintype (V j)] (t : Fin k → ℕ) (i : Fin k) :
    Fintype.card (Fin (t i) → V i) ∣ Fintype.card (∀ j : Fin k, Fin (t j) → V j) :=
  ⟨Fintype.card (∀ j : {j : Fin k // j ≠ i}, Fin (t j.1) → V j.1), by
    rw [mul_comm, card_quotient_mul_eq (V := fun j : Fin k ↦ Fin (t j) → V j) i]⟩

/-- Repaired general distinguishing threshold formula for $\square_{i=1}^k G_i^{t_i}$ of pairwise
non-isomorphic connected Cartesian prime graphs. -/
theorem distinguishingThreshold_piBoxProd_boxPower {k : ℕ} {V : Fin k → Type*}
    [∀ i, Fintype (V i)] {G : ∀ i, SimpleGraph (V i)} (hconn : ∀ i, (G i).Connected)
    (hprime : ∀ i, IsCartesianPrime (G i))
    (hnoniso : Pairwise fun i j ↦ IsEmpty (G i ≃g G j)) {t : Fin k → ℕ} :
    distinguishingThreshold (SimpleGraph.piBoxProd
      (fun i : Fin k ↦ SimpleGraph.boxPower (t i) (G i))) =
      Finset.univ.sup (fun i : Fin k ↦
        (distinguishingThreshold (SimpleGraph.boxPower (t i) (G i)) - 1) *
          (Fintype.card (∀ j : Fin k, Fin (t j) → V j) / Fintype.card (Fin (t i) → V i))) + 1 := by
  have : ∀ i, Nonempty (Fin (t i) → V i) := fun i ↦ ⟨fun _ ↦ Classical.choice (hconn i).nonempty⟩
  rw [distinguishingThreshold_piBoxProd_of_factorAutSubgroup_eq_top
    (factorAutSubgroup_piBoxProd_boxPower_eq_top hconn hprime hnoniso t)]
  congr 1; exact Finset.sup_congr rfl fun i _ ↦ by
    rw [card_quotient_eq_div (V := fun j : Fin k ↦ Fin (t j) → V j) i]

/-- Rational repaired distinguishing threshold formula for nonempty (`1 ≤ k`)
$\square_{i=1}^k G_i^{t_i}$. -/
theorem distinguishingThreshold_piBoxProd_boxPower_rat {k : ℕ} (hk : 1 ≤ k) {V : Fin k → Type*}
    [∀ i, Fintype (V i)] {G : ∀ i, SimpleGraph (V i)} (hconn : ∀ i, (G i).Connected)
    (hprime : ∀ i, IsCartesianPrime (G i))
    (hnoniso : Pairwise fun i j ↦ IsEmpty (G i ≃g G j)) {t : Fin k → ℕ} :
    (distinguishingThreshold (SimpleGraph.piBoxProd
      (fun i : Fin k ↦ SimpleGraph.boxPower (t i) (G i))) : ℚ) =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) (fun i : Fin k ↦
        ((distinguishingThreshold (SimpleGraph.boxPower (t i) (G i)) : ℚ) - 1) *
          ((Fintype.card (∀ j : Fin k, Fin (t j) → V j) : ℚ) /
            (Fintype.card (Fin (t i) → V i) : ℚ))) + 1 := by
  have : ∀ i, Nonempty (V i) := fun i ↦ (hconn i).nonempty
  have : ∀ i, Nonempty (Fin (t i) → V i) := fun i ↦ ⟨fun _ ↦ Classical.arbitrary (V i)⟩
  let hne : (Finset.univ : Finset (Fin k)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
  let gNat : Fin k → ℕ := fun i ↦
    (distinguishingThreshold (SimpleGraph.boxPower (t i) (G i)) - 1) *
      (Fintype.card (∀ j : Fin k, Fin (t j) → V j) / Fintype.card (Fin (t i) → V i))
  let gRat : Fin k → ℚ := fun i ↦
    ((distinguishingThreshold (SimpleGraph.boxPower (t i) (G i)) : ℚ) - 1) *
      ((Fintype.card (∀ j : Fin k, Fin (t j) → V j) : ℚ) / (Fintype.card (Fin (t i) → V i) : ℚ))
  have hterm : ∀ i : Fin k, (gNat i : ℚ) = gRat i := fun i ↦ by
    dsimp only [gNat, gRat]
    rw [Nat.cast_mul, Nat.cast_sub (one_le_distinguishingThreshold _), Nat.cast_one,
      Nat.cast_div (card_boxPower_dvd_card_piBoxProd_boxPower (V := V) t i)
        (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  rw [distinguishingThreshold_piBoxProd_boxPower hconn hprime hnoniso, Nat.cast_add, Nat.cast_one,
    ← Finset.sup'_eq_sup hne]
  congr 1; refine le_antisymm ?_ (Finset.sup'_le hne gRat fun i hi ↦ ?_)
  · obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' hne gNat
    rw [hmax, hterm i₀]; exact Finset.le_sup' gRat hi₀
  · rw [← hterm i]; exact Nat.cast_le.mpr (Finset.le_sup' gNat hi)

/-- Closed-form distinguishing threshold of $\square_{i=1}^k G_i^{t_i}$ (`1 ≤ t i`) in terms of
$|V_i|$ and $\theta(G_i)$. -/
theorem distinguishingThreshold_piBoxProd_boxPower_of_one_le {k : ℕ} {V : Fin k → Type*}
    [∀ i, Fintype (V i)] {G : ∀ i, SimpleGraph (V i)} (hconn : ∀ i, (G i).Connected)
    (hprime : ∀ i, IsCartesianPrime (G i))
    (hnoniso : Pairwise fun i j ↦ IsEmpty (G i ≃g G j)) {t : Fin k → ℕ} (ht : ∀ i, 1 ≤ t i) :
    distinguishingThreshold (SimpleGraph.piBoxProd
      (fun i : Fin k ↦ SimpleGraph.boxPower (t i) (G i))) =
      Finset.univ.sup (fun i : Fin k ↦
        (if t i = 1 then distinguishingThreshold (G i) - 1
         else max (Fintype.card (V i) ^ (t i - 1) * (Fintype.card (V i) + 1) / 2)
           (Fintype.card (V i) ^ (t i - 1) * (distinguishingThreshold (G i) - 1))) *
          (Fintype.card (∀ j : Fin k, Fin (t j) → V j) / Fintype.card (Fin (t i) → V i))) + 1 := by
  rw [distinguishingThreshold_piBoxProd_boxPower hconn hprime hnoniso]
  congr 1; refine Finset.sup_congr rfl fun i _ ↦ ?_; congr 1
  rcases eq_or_lt_of_le (ht i) with h1 | hgt1
  · rw [ite_eq_left h1.symm, h1.symm, Iso.distinguishingThreshold_eq (SimpleGraph.boxPowerOneIso _)]
  · rw [ite_eq_right (by omega), distinguishingThreshold_boxPower (hconn i) (hprime i) (by omega)]
    omega

private lemma pathTwoThree_connected :
    ∀ i : Fin 2, (SimpleGraph.pathGraph (![2, 3] i)).Connected := fun i ↦ by
  fin_cases i <;> exact connected_pathGraph.mpr (by decide)

private lemma pathTwoThree_prime :
    ∀ i : Fin 2, IsCartesianPrime (SimpleGraph.pathGraph (![2, 3] i)) := fun i ↦ by
  fin_cases i <;> exact isCartesianPrime_pathGraph (by decide)

private lemma pathTwoThree_pairwise_noniso :
    Pairwise fun i j : Fin 2 ↦
      IsEmpty (SimpleGraph.pathGraph (![2, 3] i) ≃g SimpleGraph.pathGraph (![2, 3] j)) := by
  intro i j hij; fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | exact isEmpty_iso_pathGraph_of_ne (by decide)

private lemma sup_univ_fin_two (g : Fin 2 → ℕ) :
    (Finset.univ : Finset (Fin 2)).sup g = max (g 0) (g 1) := by
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide, Finset.sup_insert,
    Finset.sup_singleton]

private lemma sup_univ_fin_three (g : Fin 3 → ℕ) :
    (Finset.univ : Finset (Fin 3)).sup g = max (g 0) (max (g 1) (g 2)) := by
  rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide, Finset.sup_insert,
    Finset.sup_insert, Finset.sup_singleton]

/-- Exact distinguishing threshold $\theta(P_2^2 \mathbin{\square} P_3^2) = 28$ for the mixed
Cartesian prime-power product with factors $G = (P_2, P_3)$ and exponents $t = (2, 2)$. -/
theorem distinguishingThreshold_pathTwoSq_box_pathThreeSq :
    distinguishingThreshold (SimpleGraph.piBoxProd
      (fun i : Fin 2 ↦ SimpleGraph.boxPower (![2, 2] i) (SimpleGraph.pathGraph (![2, 3] i)))) =
      28 := by
  rw [distinguishingThreshold_piBoxProd_boxPower pathTwoThree_connected pathTwoThree_prime
    pathTwoThree_pairwise_noniso]
  have hcard : Fintype.card (∀ j : Fin 2, Fin (![2, 2] j) → Fin (![2, 3] j)) = 36 := by
    rw [Fintype.card_pi, Fin.prod_univ_two]
    change Fintype.card (Fin 2 → Fin 2) * Fintype.card (Fin 2 → Fin 3) = 36; simp [Fintype.card_fin]
  rw [hcard, sup_univ_fin_two]
  change max
      ((distinguishingThreshold (SimpleGraph.boxPower 2 (SimpleGraph.pathGraph 2)) - 1) *
        (36 / Fintype.card (Fin 2 → Fin 2)))
      ((distinguishingThreshold (SimpleGraph.boxPower 2 (SimpleGraph.pathGraph 3)) - 1) *
        (36 / Fintype.card (Fin 2 → Fin 3))) + 1 = 28
  rw [distinguishingThreshold_boxPower (connected_pathGraph.mpr (by decide))
      (isCartesianPrime_pathGraph (by decide)) le_rfl,
    distinguishingThreshold_boxPower (connected_pathGraph.mpr (by decide))
      (isCartesianPrime_pathGraph (by decide)) le_rfl,
    distinguishingThreshold_pathGraph_nat (by decide),
    distinguishingThreshold_pathGraph_nat (by decide)]
  simp only [Fintype.card_fun, Fintype.card_fin]; decide

/-- First counterexample to the unrepaired mixed-power display equation (without $+ 1$): on
$G = P_2^2 \mathbin{\square} P_3^2$ (`t = ![2, 2]`), $\theta(G) = 28 \ne 27$. -/
theorem distinguishingThreshold_pathTwoSq_box_pathThreeSq_ne_unrepaired :
    distinguishingThreshold (SimpleGraph.piBoxProd
      (fun i : Fin 2 ↦ SimpleGraph.boxPower (![2, 2] i) (SimpleGraph.pathGraph (![2, 3] i)))) ≠
      Finset.univ.sup (fun i : Fin 2 ↦
        (distinguishingThreshold
            (SimpleGraph.boxPower (![2, 2] i) (SimpleGraph.pathGraph (![2, 3] i))) - 1) *
          (Fintype.card (∀ j : Fin 2, Fin (![2, 2] j) → Fin (![2, 3] j)) /
            Fintype.card (Fin (![2, 2] i) → Fin (![2, 3] i)))) := by
  have hlhs := distinguishingThreshold_pathTwoSq_box_pathThreeSq
  have hrhs := distinguishingThreshold_piBoxProd_boxPower pathTwoThree_connected
    pathTwoThree_prime pathTwoThree_pairwise_noniso (t := ![2, 2])
  omega

/-- Exact distinguishing threshold $\theta(P_2^1 \mathbin{\square} P_3^1) = 5$ for the mixed
Cartesian prime-power product with factors $G = (P_2, P_3)$ and exponents $t = (1, 1)$. -/
theorem distinguishingThreshold_pathTwo_box_pathThree_mixed :
    distinguishingThreshold (SimpleGraph.piBoxProd
      (fun i : Fin 2 ↦ SimpleGraph.boxPower (![1, 1] i) (SimpleGraph.pathGraph (![2, 3] i)))) =
      5 := by
  rw [distinguishingThreshold_piBoxProd_boxPower pathTwoThree_connected pathTwoThree_prime
    pathTwoThree_pairwise_noniso]
  have hcard : Fintype.card (∀ j : Fin 2, Fin (![1, 1] j) → Fin (![2, 3] j)) = 6 := by
    rw [Fintype.card_pi, Fin.prod_univ_two]
    change Fintype.card (Fin 1 → Fin 2) * Fintype.card (Fin 1 → Fin 3) = 6; simp [Fintype.card_fin]
  rw [hcard, sup_univ_fin_two]
  change max
      ((distinguishingThreshold (SimpleGraph.boxPower 1 (SimpleGraph.pathGraph 2)) - 1) *
        (6 / Fintype.card (Fin 1 → Fin 2)))
      ((distinguishingThreshold (SimpleGraph.boxPower 1 (SimpleGraph.pathGraph 3)) - 1) *
        (6 / Fintype.card (Fin 1 → Fin 3))) + 1 = 5
  rw [Iso.distinguishingThreshold_eq (SimpleGraph.boxPowerOneIso (SimpleGraph.pathGraph 2)),
    Iso.distinguishingThreshold_eq (SimpleGraph.boxPowerOneIso (SimpleGraph.pathGraph 3)),
    distinguishingThreshold_pathGraph_nat (by decide),
    distinguishingThreshold_pathGraph_nat (by decide)]
  simp only [Fintype.card_fun, Fintype.card_fin]; decide

/-- Second counterexample to the unrepaired mixed-power display equation (without $+ 1$): on
$G = P_2^1 \mathbin{\square} P_3^1$ (`t = ![1, 1]`), $\theta(G) = 5 \ne 4$. -/
theorem distinguishingThreshold_pathTwo_box_pathThree_ne_unrepaired :
    distinguishingThreshold (SimpleGraph.piBoxProd
      (fun i : Fin 2 ↦ SimpleGraph.boxPower (![1, 1] i) (SimpleGraph.pathGraph (![2, 3] i)))) ≠
      Finset.univ.sup (fun i : Fin 2 ↦
        (distinguishingThreshold
            (SimpleGraph.boxPower (![1, 1] i) (SimpleGraph.pathGraph (![2, 3] i))) - 1) *
          (Fintype.card (∀ j : Fin 2, Fin (![1, 1] j) → Fin (![2, 3] j)) /
            Fintype.card (Fin (![1, 1] i) → Fin (![2, 3] i)))) := by
  have hlhs := distinguishingThreshold_pathTwo_box_pathThree_mixed
  have hrhs := distinguishingThreshold_piBoxProd_boxPower pathTwoThree_connected
    pathTwoThree_prime pathTwoThree_pairwise_noniso (t := ![1, 1])
  omega

/-- Concrete 3-factor prime graph family $(P_3, P_4, C_5)$ on `(Fin 3, Fin 4, Fin 5)` witnessing
joint satisfiability of the mixed-power threshold hypotheses across path and cycle factors. -/
def mixedPrimePowerWitnessFamily : ∀ i : Fin 3, SimpleGraph (Fin (![3, 4, 5] i))
  | 0 => SimpleGraph.pathGraph 3
  | 1 => SimpleGraph.pathGraph 4
  | 2 => SimpleGraph.cycleGraph 5

/-- Intended-domain non-vacuity and exact threshold evaluation for the 900-vertex 3-factor mixed
Cartesian prime-power product $P_3^2 \mathbin{\square} P_4^1 \mathbin{\square} C_5^2$: all
hypotheses (`Connected`, `IsCartesianPrime`, pairwise non-isomorphism, and `1 ≤ t i`) hold jointly,
and $\theta(P_3^2 \mathbin{\square} P_4^1 \mathbin{\square} C_5^2) = 601$. -/
theorem distinguishingThreshold_mixedPrimePowerWitness :
    (∀ i : Fin 3, (mixedPrimePowerWitnessFamily i).Connected) ∧
    (∀ i : Fin 3, IsCartesianPrime (mixedPrimePowerWitnessFamily i)) ∧
    Pairwise (fun i j : Fin 3 ↦
      IsEmpty (mixedPrimePowerWitnessFamily i ≃g mixedPrimePowerWitnessFamily j)) ∧
    (∀ i : Fin 3, 1 ≤ (![2, 1, 2] : Fin 3 → ℕ) i) ∧
    distinguishingThreshold (SimpleGraph.piBoxProd
      (fun i : Fin 3 ↦ SimpleGraph.boxPower (![2, 1, 2] i) (mixedPrimePowerWitnessFamily i))) =
      601 := by
  have hconn : ∀ i : Fin 3, (mixedPrimePowerWitnessFamily i).Connected := fun i ↦ by
    fin_cases i
    · exact connected_pathGraph.mpr (by decide)
    · exact connected_pathGraph.mpr (by decide)
    · exact connected_cycleGraph_add_one (n := 4)
  have hprime : ∀ i : Fin 3, IsCartesianPrime (mixedPrimePowerWitnessFamily i) := fun i ↦ by
    fin_cases i
    · exact isCartesianPrime_pathGraph (by decide)
    · exact isCartesianPrime_pathGraph (by decide)
    · exact isCartesianPrime_cycleGraph (by decide) (by decide)
  have hnoniso : Pairwise (fun i j : Fin 3 ↦
      IsEmpty (mixedPrimePowerWitnessFamily i ≃g mixedPrimePowerWitnessFamily j)) := by
    intro i j hij; refine ⟨fun e ↦ ?_⟩
    have hc := Fintype.card_congr e.toEquiv; rw [Fintype.card_fin, Fintype.card_fin] at hc
    fin_cases i <;> fin_cases j <;> simp_all
  have ht : ∀ i : Fin 3, 1 ≤ (![2, 1, 2] : Fin 3 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  refine ⟨hconn, hprime, hnoniso, ht, ?_⟩
  rw [distinguishingThreshold_piBoxProd_boxPower hconn hprime hnoniso]
  have hcard : Fintype.card (∀ j : Fin 3, Fin (![2, 1, 2] j) → Fin (![3, 4, 5] j)) = 900 := by
    rw [Fintype.card_pi, Fin.prod_univ_three]
    change Fintype.card (Fin 2 → Fin 3) * Fintype.card (Fin 1 → Fin 4) *
      Fintype.card (Fin 2 → Fin 5) = 900
    simp [Fintype.card_fin]
  rw [hcard, sup_univ_fin_three]
  change max
      ((distinguishingThreshold (SimpleGraph.boxPower 2 (SimpleGraph.pathGraph 3)) - 1) *
        (900 / Fintype.card (Fin 2 → Fin 3)))
      (max
        ((distinguishingThreshold (SimpleGraph.boxPower 1 (SimpleGraph.pathGraph 4)) - 1) *
          (900 / Fintype.card (Fin 1 → Fin 4)))
        ((distinguishingThreshold (SimpleGraph.boxPower 2 (SimpleGraph.cycleGraph 5)) - 1) *
          (900 / Fintype.card (Fin 2 → Fin 5)))) + 1 = 601
  rw [distinguishingThreshold_boxPower (connected_pathGraph.mpr (by decide))
      (isCartesianPrime_pathGraph (by decide)) le_rfl,
    Iso.distinguishingThreshold_eq (SimpleGraph.boxPowerOneIso (SimpleGraph.pathGraph 4)),
    distinguishingThreshold_boxPower (connected_cycleGraph_add_one (n := 4))
      (isCartesianPrime_cycleGraph (by decide) (by decide)) le_rfl,
    distinguishingThreshold_pathGraph_nat (by decide),
    distinguishingThreshold_pathGraph_nat (by decide),
    distinguishingThreshold_cycleGraph_nat (by decide)]
  simp only [Fintype.card_fun, Fintype.card_fin]; decide

end MixedPowers

end Papers.arxiv_2108_00635
