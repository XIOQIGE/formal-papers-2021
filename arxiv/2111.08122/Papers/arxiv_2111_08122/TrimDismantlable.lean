module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Defant, Nathan Williams, "Semidistrim
   Lattices", arXiv:2111.08122, https://arxiv.org/abs/2111.08122. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08122.Dismantlable

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Sort

/-!
# Trim Lattices are Compatibly Dismantlable

This module formalizes the trim-lattice part of Section 4.2 of Colin Defant and Nathan Williams,
*Semidistrim Lattices* (`arXiv:2111.08122v1`), proving from first principles under standard Lean
axioms that dismantling a nontrivial finite trim lattice at the bottom atom $j_0 = c_1$ of a
left-modular extremal chain and its paired meet-prime $m_0 = \kappa_L(j_0)$ preserves trimness on
both $[j_0, \top]$ and $[\bot, m_0]$ with compatible irreducible bijections $\alpha$ and $\beta$
(`\cite[Theorem 1]{thomas2006analogue}`, `\cite[Proposition 3.13]{thomas2019rowmotion}`), and
concluding Proposition 4.4 (`isCompatiblyDismantlable_of_isTrimLattice`).

## Main declarations

- `leftModularChain_length_bound`: every strict chain in a finite bounded lattice with a saturated
  left-modular chain of length `k` has length at most `k`.
- `exists_trim_chain`: every finite trim lattice admits a single saturated chain of left-modular
  elements of length $|\mathcal{J}_L| = |\mathcal{M}_L|$.
- `isTrimLattice_dismantling_step`: explicit trim dismantling step producing a prime pair
  `(j₀, m₀)` with `outNeighbors hL j₀' = ∅`, trim intervals $[j_0, \top]$ and $[\bot, m_0]$, and
  compatible $\alpha$ and $\beta$ bijections.
- `isCompatiblyDismantlable_of_isTrimLattice` (Proposition 4.4).

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2111_08122

/-- Dedekind-chain length bound for left-modular chains: if $\bot = c_0 \lessdot \cdots \lessdot
c_k = \top$ is a saturated chain of left-modular elements in a finite bounded lattice `L`, then
every strict chain $d_0 < d_1 < \cdots < d_m$ in `L` has length $m \le k$. -/
theorem leftModularChain_length_bound {L : Type*} [Lattice L] [BoundedOrder L]
    {k : ℕ} {c : ℕ → L} (hc0 : c 0 = ⊥) (hck : c k = ⊤) (hcov : ∀ i < k, c i ⋖ c (i + 1))
    (hlm : ∀ i ≤ k, Order.IsLeftModular (c i)) {m : ℕ} {d : Fin (m + 1) → L}
    (hd : StrictMono d) : m ≤ k := by
  classical
  let stepSet : L → Finset (Fin k) := fun x ↦
    Finset.univ.filter fun i : Fin k ↦ c (i.1 + 1) ≤ x ⊔ c i.1
  have hmono : ∀ {x y : L}, x ≤ y → stepSet x ⊆ stepSet y := fun hxy i hi ↦ by
    simp only [stepSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans (sup_le_sup_right hxy (c i.1))
  have hstrict : ∀ {x y : L}, x < y → (stepSet x).card < (stepSet y).card := by
    intro x y hxy
    refine Finset.card_lt_card (lt_of_le_of_ne (hmono hxy.le) fun heq ↦ hxy.ne ?_)
    have hind : ∀ i ≤ k, (x ⊔ c i) ⊓ y = x := by
      intro i
      induction i with
      | zero =>
        intro _
        rw [hc0, sup_bot_eq, inf_eq_left.mpr hxy.le]
      | succ i ih =>
        intro hi1
        have hi_lt : i < k := hi1
        have ih' := ih (Nat.le_of_succ_le hi1)
        rcases (hcov i hi_lt).eq_or_eq (le_inf (hcov i hi_lt).le le_sup_right) inf_le_left with
          hmeet | hmeet
        · have hlm1 := hlm (i + 1) hi1 x (y ⊔ c i) (hxy.le.trans le_sup_left)
          have h1 : (x ⊔ c (i + 1)) ⊓ (y ⊔ c i) = x ⊔ c i := by
            rw [hlm1, hmeet]
          calc (x ⊔ c (i + 1)) ⊓ y
              = (x ⊔ c (i + 1)) ⊓ ((y ⊔ c i) ⊓ y) := by
                rw [inf_eq_right.mpr (le_sup_left : y ≤ y ⊔ c i)]
            _ = ((x ⊔ c (i + 1)) ⊓ (y ⊔ c i)) ⊓ y := (inf_assoc _ _ _).symm
            _ = (x ⊔ c i) ⊓ y := by rw [h1]
            _ = x := ih'
        · have hc_le_y : c (i + 1) ≤ y ⊔ c i := inf_eq_left.mp hmeet
          have hmem_y : (⟨i, hi_lt⟩ : Fin k) ∈ stepSet y := by
            simp [stepSet, hc_le_y]
          rw [← heq] at hmem_y
          have hc_le_x : c (i + 1) ≤ x ⊔ c i := by simpa [stepSet] using hmem_y
          have hsup_eq : x ⊔ c (i + 1) = x ⊔ c i :=
            le_antisymm (sup_le le_sup_left hc_le_x)
              (sup_le_sup_left (hcov i hi_lt).le x)
          rw [hsup_eq, ih']
    have htop := hind k le_rfl
    rw [hck, sup_top_eq, top_inf_eq] at htop
    exact htop.symm
  have hchain : ∀ r : Fin (m + 1), r.1 ≤ (stepSet (d r)).card := by
    intro ⟨r, hr⟩
    induction r with
    | zero => exact Nat.zero_le _
    | succ r ihr =>
      have h1 := ihr (Nat.lt_of_succ_lt hr)
      have h2 := hstrict (hd (show (⟨r, Nat.lt_of_succ_lt hr⟩ : Fin (m + 1)) < ⟨r + 1, hr⟩ from
        Nat.lt_succ_self r))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2)
  have hm_le := hchain ⟨m, Nat.lt_succ_self m⟩
  exact hm_le.trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k))

/-- In any finite trim lattice `L`, there exists a single saturated chain $\bot = c_0 \lessdot
\cdots \lessdot c_n = \top$ of left-modular elements of maximum length
$n = |\mathcal{J}_L| = |\mathcal{M}_L|$. -/
theorem exists_trim_chain {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    [Order.IsTrimLattice L] :
    ∃ (n : ℕ) (c : ℕ → L),
      c 0 = ⊥ ∧ c n = ⊤ ∧ (∀ i < n, c i ⋖ c (i + 1)) ∧ (∀ i ≤ n, Order.IsLeftModular (c i)) ∧
        Nat.card (JoinIrred L) = n ∧ Nat.card (MeetIrred L) = n := by
  obtain ⟨k, c, hc0, hck, hcov, hlm⟩ :=
    Order.IsLeftModularLattice.exists_saturatedChain_isLeftModular (L := L)
  obtain ⟨n, e, he0, hen, hecov, _, hJ, hM⟩ :=
    Order.IsExtremalLattice.exists_extremal_chain (L := L)
  have hk_le_n : k ≤ n := (Order.saturatedChain_length_le_card_supIrred hcov).trans_eq hJ
  have he_strict : StrictMono (fun i : Fin (n + 1) ↦ e i.1) := by
    intro a b hab
    have hstep : ∀ (q p : ℕ), q ≤ n → p < q → e p < e q := by
      intro q
      induction q with
      | zero => intro p _ hp; exact (Nat.not_lt_zero p hp).elim
      | succ q ih =>
        intro p hq hp
        rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp' | rfl
        · exact (ih p (Nat.le_of_succ_le hq) hp').trans (hecov q hq).lt
        · exact (hecov p hq).lt
    exact hstep b.1 a.1 (Nat.lt_succ_iff.mp b.2) hab
  have hn_le_k : n ≤ k := leftModularChain_length_bound hc0 hck hcov hlm he_strict
  obtain rfl : k = n := le_antisymm hk_le_n hn_le_k
  exact ⟨k, c, hc0, hck, hcov, hlm, hJ, hM⟩

/-- Key structural theorem (`\cite[Theorem 1]{thomas2006analogue}`,
`\cite[Proposition 3.13]{thomas2019rowmotion}`): in a nontrivial finite trim lattice `L`, the
bottom atom $j_0 = c_1$ of a left-modular extremal chain and its paired meet-prime $m_0 =
\kappa_L(j_0)$ satisfy `outNeighbors hL j₀' = ∅`, and both $[j_0, \top]$ and $[\bot, m_0]$ are
trim lattices satisfying the $\alpha$ and $\beta$ compatibility conditions. -/
theorem isTrimLattice_dismantling_step {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    [Order.IsTrimLattice L] [Nontrivial L] :
    let hL := isUniquelyPairedLattice_of_isTrimLattice (L := L)
    ∃ (j₀ m₀ : L) (hp : Order.IsPrimePair j₀ m₀)
      (_ : Order.IsTrimLattice (Set.Ici j₀)) (_ : Order.IsTrimLattice (Set.Iic m₀)),
      outNeighbors hL ⟨j₀, hp.supPrime.supIrred⟩ = ∅ ∧
      (let hU := isUniquelyPairedLattice_of_isTrimLattice (L := Set.Ici j₀)
      (∃ hα_irred : ∀ j : JoinIrred L, j₀ ≤ (uniquePairing hL j : L) →
          SupIrred (⟨j₀ ⊔ (j : L), Set.mem_Ici.mpr le_sup_left⟩ : Set.Ici j₀),
        Function.Bijective
          (fun j : {j : JoinIrred L // j₀ ≤ (uniquePairing hL j : L)} ↦
            (⟨⟨j₀ ⊔ (j.1 : L), Set.mem_Ici.mpr le_sup_left⟩,
              hα_irred j.1 j.2⟩ : JoinIrred (Set.Ici j₀))) ∧
        ∀ (j : JoinIrred L) (hj : j₀ ≤ (uniquePairing hL j : L)),
          (((uniquePairing hU ⟨⟨j₀ ⊔ (j : L), Set.mem_Ici.mpr le_sup_left⟩, hα_irred j hj⟩ :
            MeetIrred (Set.Ici j₀)) : Set.Ici j₀) : L) = (uniquePairing hL j : L))) ∧
      (let hD := isUniquelyPairedLattice_of_isTrimLattice (L := Set.Iic m₀)
      (∃ hβ_irred : ∀ m : MeetIrred L, ((uniquePairing hL).symm m : L) ≤ m₀ →
          InfIrred (⟨m₀ ⊓ (m : L), Set.mem_Iic.mpr inf_le_left⟩ : Set.Iic m₀),
        Function.Bijective
          (fun m : {m : MeetIrred L // ((uniquePairing hL).symm m : L) ≤ m₀} ↦
            (⟨⟨m₀ ⊓ (m.1 : L), Set.mem_Iic.mpr inf_le_left⟩,
              hβ_irred m.1 m.2⟩ : MeetIrred (Set.Iic m₀))) ∧
        ∀ (m : MeetIrred L) (hm : ((uniquePairing hL).symm m : L) ≤ m₀),
          ((((uniquePairing hD).symm ⟨⟨m₀ ⊓ (m : L), Set.mem_Iic.mpr inf_le_left⟩, hβ_irred m hm⟩ :
            JoinIrred (Set.Iic m₀)) : Set.Iic m₀) : L) = ((uniquePairing hL).symm m : L))) := by
  classical
  intro hL
  obtain ⟨n, c, hc0, hcn, hcov, hlm, hJ, hM⟩ := exists_trim_chain (L := L)
  have hn : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ top_ne_bot (hcn.symm.trans (hn0 ▸ hc0))
  let d := extremalChainDataOfChain hc0 hcn hcov hJ hM
  have hκ_eq : uniquePairing hL = d.joinOfIdx.symm.trans d.meetOfIdx :=
    (eq_uniquePairing_of_isLatticePairing hL (d.isLatticePairing_and_unique hcov).1).symm
  obtain ⟨hj0_eq, _, hout0, hprime0⟩ := d.supPrime_atom_zero hc0 hcov hL hn
  set j₀ := c 1
  obtain ⟨m₀, hp⟩ := (Order.supPrime_iff_exists_isPrimePair j₀).mp hprime0
  have hj0_sub_eq : (⟨j₀, hp.supPrime.supIrred⟩ : JoinIrred L) = d.joinOfIdx ⟨0, hn⟩ :=
    Subtype.ext hj0_eq.symm
  have hout0' : outNeighbors hL ⟨j₀, hp.supPrime.supIrred⟩ = ∅ := hj0_sub_eq.symm ▸ hout0
  have hm0_eq : (d.meetOfIdx ⟨0, hn⟩ : L) = m₀ := by
    have h1 := (uniquePairing_isLatticePairing hL).apply_eq_of_isPrimePair hp
    rw [hj0_sub_eq, hκ_eq] at h1
    simpa using h1
  have hchain_mono : ∀ {a b : ℕ}, a ≤ b → b ≤ n → c a ≤ c b := by
    intro a b hab hb
    induction b with
    | zero => obtain rfl := Nat.eq_zero_of_le_zero hab; exact le_rfl
    | succ b ih =>
      rcases Nat.of_le_succ hab with hab' | rfl
      · exact (ih hab' (Nat.le_of_succ_le hb)).trans (hcov b (Nat.lt_of_succ_le hb)).le
      · exact le_rfl
  -- Part 1: Upper interval `Set.Ici j₀`
  let cU : ℕ → Set.Ici j₀ := fun i ↦
    if hi : i + 1 ≤ n then ⟨c (i + 1), hchain_mono (Nat.succ_le_succ (Nat.zero_le i)) hi⟩
    else ⊤
  have hcU0 : cU 0 = ⊥ := Subtype.ext (by simp [cU, hn, j₀])
  have hcUn : cU (n - 1) = ⊤ := by
    apply Subtype.ext
    have h1 : (n - 1) + 1 = n := Nat.sub_add_cancel hn
    simp [cU, h1, hcn]
  have hcU_cov : ∀ i < n - 1, cU i ⋖ cU (i + 1) := by
    intro i hi
    rw [ici_covBy_iff]
    have h1 : i + 1 ≤ n := by omega
    have h2 : i + 1 + 1 ≤ n := by omega
    simp only [cU, h1, h2, ↓reduceDIte]
    exact hcov (i + 1) (by omega)
  have hcU_lm : ∀ i ≤ n - 1, Order.IsLeftModular (cU i) := by
    intro i hi y z hyz
    apply Subtype.ext
    have h1 : i + 1 ≤ n := by omega
    simp only [cU, h1, ↓reduceDIte]
    exact hlm (i + 1) h1 y.1 z.1 hyz
  have hLM_U : Order.IsLeftModularLattice (Set.Ici j₀) :=
    ⟨⟨n - 1, cU, hcU0, hcUn, hcU_cov, hcU_lm⟩⟩
  let idxMU_aux : Fin (n - 1) ≃ {m : MeetIrred L // j₀ ≤ (m : L)} :=
    { toFun := fun i ↦ ⟨d.meetOfIdx ⟨i.1 + 1, by omega⟩,
        (hchain_mono (Nat.succ_le_succ (Nat.zero_le i.1)) (by omega)).trans
          ((d.inf_eq ⟨i.1 + 1, by omega⟩).symm.le.trans inf_le_left)⟩
      invFun := fun m ↦
        let k := d.meetOfIdx.symm m.1
        have hk0 : k.1 ≠ 0 := fun h0 ↦ by
          have hk_eq : k = ⟨0, hn⟩ := Fin.ext h0
          have hm_eq : m.1 = d.meetOfIdx ⟨0, hn⟩ := by
            rw [← hk_eq]; exact (d.meetOfIdx.apply_symm_apply m.1).symm
          exact hp.not_le ((congrArg Subtype.val hm_eq ▸ m.2).trans hm0_eq.le)
        ⟨k.1 - 1, by omega⟩
      left_inv := fun i ↦ by simp
      right_inv := fun m ↦ by
        apply Subtype.ext
        set k := d.meetOfIdx.symm m.1
        have hk0 : 0 < k.1 := Nat.pos_of_ne_zero fun h0 ↦ by
          have hk_eq : k = ⟨0, hn⟩ := Fin.ext h0
          have hm_eq : m.1 = d.meetOfIdx ⟨0, hn⟩ := by
            rw [← hk_eq]; exact (d.meetOfIdx.apply_symm_apply m.1).symm
          exact hp.not_le ((congrArg Subtype.val hm_eq ▸ m.2).trans hm0_eq.le)
        have hk_sub : (⟨(d.meetOfIdx.symm m.1).1 - 1 + 1, by omega⟩ : Fin n) = k :=
          Fin.ext (Nat.sub_add_cancel hk0)
        change d.meetOfIdx ⟨(d.meetOfIdx.symm m.1).1 - 1 + 1, _⟩ = m.1
        rw [hk_sub]
        exact d.meetOfIdx.apply_symm_apply m.1 }
  let idxMU : Fin (n - 1) ≃ MeetIrred (Set.Ici j₀) := idxMU_aux.trans (iciMeetIrredEquiv j₀).symm
  have hcardMU : Nat.card (MeetIrred (Set.Ici j₀)) = n - 1 := by
    simpa using (Nat.card_congr idxMU).symm
  let _ : Fintype (JoinIrred (Set.Ici j₀)) := Fintype.ofFinite _
  have hge_JU : n - 1 ≤ Fintype.card (JoinIrred (Set.Ici j₀)) := by
    rw [← Nat.card_eq_fintype_card]
    exact Order.saturatedChain_length_le_card_supIrred hcU_cov
  let candU : Fin (n - 1) → Set.Ici j₀ := fun i ↦
    ⟨j₀ ⊔ (d.joinOfIdx ⟨i.1 + 1, by omega⟩ : L), Set.mem_Ici.mpr le_sup_left⟩
  have hJU_sub : ∀ j' : JoinIrred (Set.Ici j₀), ∃ i : Fin (n - 1), j'.1 = candU i := by
    intro j'
    obtain ⟨s, hs_sup, hs_irred⟩ := exists_supIrred_decomposition (j'.1 : L)
    let s' := s.erase j₀
    have hsup_eq :
        s'.sup (fun u : L ↦ (⟨j₀ ⊔ u, Set.mem_Ici.mpr le_sup_left⟩ : Set.Ici j₀)) = j'.1 := by
      apply le_antisymm
      · refine Finset.sup_le fun u hu ↦ ?_
        have hu_le : u ≤ (j'.1 : L) :=
          hs_sup ▸ Finset.le_sup (f := id) (Finset.mem_of_mem_erase hu)
        exact sup_le j'.1.2 hu_le
      · rw [← Subtype.coe_le_coe]
        have hcoe : ∀ t : Finset L,
            (((t.sup fun u : L ↦
              (⟨j₀ ⊔ u, Set.mem_Ici.mpr le_sup_left⟩ : Set.Ici j₀)) : Set.Ici j₀) : L) =
              j₀ ⊔ t.sup id := by
          intro t
          induction t using Finset.induction_on with
          | empty =>
            rw [Finset.sup_empty, Finset.sup_empty]
            exact (sup_bot_eq j₀).symm
          | insert a t _ ih =>
            rw [Finset.sup_insert, Finset.sup_insert]
            change (j₀ ⊔ a) ⊔
              (((t.sup fun u : L ↦
                (⟨j₀ ⊔ u, Set.mem_Ici.mpr le_sup_left⟩ : Set.Ici j₀)) : Set.Ici j₀) : L) =
              j₀ ⊔ (a ⊔ t.sup id)
            rw [ih]
            ac_rfl
        rw [hcoe]
        conv_lhs => rw [← hs_sup]
        refine Finset.sup_le fun u hu ↦ ?_
        by_cases huj : u = j₀
        · exact huj ▸ le_sup_left
        · exact (Finset.le_sup (f := id) (Finset.mem_erase.mpr ⟨huj, hu⟩)).trans le_sup_right
    have hex_u :
        ∃ u ∈ s', (⟨j₀ ⊔ u, Set.mem_Ici.mpr le_sup_left⟩ : Set.Ici j₀) = j'.1 := by
      have hne_bot : j'.1 ≠ (⊥ : Set.Ici j₀) := j'.2.ne_bot
      have hind_sup : ∀ t : Finset L,
          t.sup (fun u : L ↦ (⟨j₀ ⊔ u, Set.mem_Ici.mpr le_sup_left⟩ : Set.Ici j₀)) = j'.1 →
          ∃ u ∈ t, (⟨j₀ ⊔ u, Set.mem_Ici.mpr le_sup_left⟩ : Set.Ici j₀) = j'.1 := by
        intro t
        induction t using Finset.induction_on with
        | empty => intro h; exact absurd h.symm hne_bot
        | insert a t _ ih =>
          intro h
          rw [Finset.sup_insert] at h
          rcases j'.2.2 h with ha | ht
          · exact ⟨a, Finset.mem_insert_self a t, ha⟩
          · obtain ⟨u, hu, hu_eq⟩ := ih ht
            exact ⟨u, Finset.mem_insert_of_mem hu, hu_eq⟩
      exact hind_sup s' hsup_eq
    obtain ⟨u, hu_mem, hu_eq⟩ := hex_u
    have hu_ir : SupIrred u := hs_irred (Finset.mem_of_mem_erase hu_mem)
    have hu_ne : u ≠ j₀ := (Finset.mem_erase.mp hu_mem).1
    let k := d.joinOfIdx.symm ⟨u, hu_ir⟩
    have hk_eq : d.joinOfIdx k = ⟨u, hu_ir⟩ := d.joinOfIdx.apply_symm_apply _
    have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero fun hk0 ↦ by
      have hk0' : k = ⟨0, hn⟩ := Fin.ext hk0
      rw [hk0'] at hk_eq
      exact hu_ne ((congrArg Subtype.val hk_eq).symm.trans hj0_eq)
    refine ⟨⟨k.1 - 1, by omega⟩, ?_⟩
    have hk_sub : (⟨k.1 - 1 + 1, by omega⟩ : Fin n) = k := Fin.ext (Nat.sub_add_cancel hk_pos)
    simpa [candU, hk_sub, hk_eq] using hu_eq.symm
  let pickIdxU : JoinIrred (Set.Ici j₀) → Fin (n - 1) := fun j' ↦ (hJU_sub j').choose
  have hpickIdxU_inj : Function.Injective pickIdxU := by
    intro j₁ j₂ h
    have h' : (hJU_sub j₁).choose = (hJU_sub j₂).choose := h
    apply Subtype.ext
    rw [(hJU_sub j₁).choose_spec, (hJU_sub j₂).choose_spec, h']
  have hle_JU : Fintype.card (JoinIrred (Set.Ici j₀)) ≤ n - 1 := by
    simpa using Fintype.card_le_of_injective pickIdxU hpickIdxU_inj
  have hcardJU_fin : Fintype.card (JoinIrred (Set.Ici j₀)) = Fintype.card (Fin (n - 1)) := by
    rw [Fintype.card_fin]; exact le_antisymm hle_JU hge_JU
  have hpickIdxU_bij : Function.Bijective pickIdxU :=
    (Fintype.bijective_iff_injective_and_card pickIdxU).mpr ⟨hpickIdxU_inj, hcardJU_fin⟩
  have hcardJU : Nat.card (JoinIrred (Set.Ici j₀)) = n - 1 := by
    rw [Nat.card_eq_fintype_card, hcardJU_fin, Fintype.card_fin]
  have hExt_U : Order.IsExtremalLattice (Set.Ici j₀) :=
    (Order.isExtremalLattice_iff_exists_saturatedChain (L := Set.Ici j₀)).mpr
      ⟨n - 1, cU, hcU0, hcUn, hcU_cov, hcardJU, hcardMU⟩
  have hTrim_U : Order.IsTrimLattice (Set.Ici j₀) :=
    (Order.isTrimLattice_iff (L := Set.Ici j₀)).mpr ⟨hExt_U, hLM_U⟩
  have hcandU_irred : ∀ i : Fin (n - 1), SupIrred (candU i) := by
    intro i
    obtain ⟨j', hj'⟩ := hpickIdxU_bij.2 i
    have heq : j'.1 = candU i := hj' ▸ (hJU_sub j').choose_spec
    exact heq ▸ j'.2
  have hdom_iff : ∀ j : JoinIrred L, j₀ ≤ (uniquePairing hL j : L) ↔ j ≠ d.joinOfIdx ⟨0, hn⟩ := by
    intro j
    constructor
    · intro hj h_eq
      rw [h_eq, hκ_eq] at hj
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at hj
      exact hp.not_le (hj.trans hm0_eq.le)
    · intro hne
      by_contra hnot
      have hadj : (galoisGraph hL).Adj (d.joinOfIdx ⟨0, hn⟩) j :=
        (galoisGraph_adj hL _ _).mpr ⟨by rwa [hj0_eq], hne.symm⟩
      have hmem : j ∈ outNeighbors hL (d.joinOfIdx ⟨0, hn⟩) :=
        (mem_outNeighbors_iff hL).mpr hadj
      rw [hout0] at hmem
      exact hmem
  let domU_equiv : {j : JoinIrred L // j₀ ≤ (uniquePairing hL j : L)} ≃ Fin (n - 1) :=
    { toFun := fun j ↦
        let k := d.joinOfIdx.symm j.1
        have hk0 : 0 < k.1 := Nat.pos_of_ne_zero fun h0 ↦
          (hdom_iff j.1).mp j.2 (by
            have hk : k = ⟨0, hn⟩ := Fin.ext h0
            rw [← hk]; exact (d.joinOfIdx.apply_symm_apply j.1).symm)
        ⟨k.1 - 1, by omega⟩
      invFun := fun i ↦ ⟨d.joinOfIdx ⟨i.1 + 1, by omega⟩,
        (hdom_iff _).mpr fun heq ↦ by
          have h : i.1 + 1 = 0 := Fin.ext_iff.mp (d.joinOfIdx.injective heq)
          omega⟩
      left_inv := fun j ↦ by
        apply Subtype.ext
        set k := d.joinOfIdx.symm j.1
        have hk0 : 0 < k.1 := Nat.pos_of_ne_zero fun h0 ↦
          (hdom_iff j.1).mp j.2 (by
            have hk : k = ⟨0, hn⟩ := Fin.ext h0
            rw [← hk]; exact (d.joinOfIdx.apply_symm_apply j.1).symm)
        have hk_sub : (⟨(d.joinOfIdx.symm j.1).1 - 1 + 1, by omega⟩ : Fin n) = k :=
          Fin.ext (Nat.sub_add_cancel hk0)
        change d.joinOfIdx ⟨(d.joinOfIdx.symm j.1).1 - 1 + 1, _⟩ = j.1
        rw [hk_sub]
        exact d.joinOfIdx.apply_symm_apply j.1
      right_inv := fun i ↦ by simp }
  have hα_irred : ∀ j : JoinIrred L, j₀ ≤ (uniquePairing hL j : L) →
      SupIrred (⟨j₀ ⊔ (j : L), Set.mem_Ici.mpr le_sup_left⟩ : Set.Ici j₀) := by
    intro j hj
    obtain ⟨i, hi⟩ : ∃ i : Fin (n - 1), d.joinOfIdx ⟨i.1 + 1, by omega⟩ = j :=
      ⟨domU_equiv ⟨j, hj⟩, congrArg Subtype.val (domU_equiv.symm_apply_apply ⟨j, hj⟩)⟩
    have hcand_eq : candU i = ⟨j₀ ⊔ (j : L), Set.mem_Ici.mpr le_sup_left⟩ := by
      apply Subtype.ext; simp [candU, hi]
    exact hcand_eq ▸ hcandU_irred i
  -- Part 2: Lower interval `Set.Iic m₀`
  let stepS : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n ↦ (d.joinOfIdx i : L) ≤ m₀
  let r := stepS.card
  let d_raw : ℕ → Set.Iic m₀ := fun k ↦
    if hk : k ≤ n then ⟨m₀ ⊓ c k, Set.mem_Iic.mpr inf_le_left⟩ else ⊤
  have hd_lm : ∀ k ≤ n, Order.IsLeftModular (d_raw k) := by
    intro k hk y z hyz
    apply Subtype.ext
    simp only [d_raw, hk, ↓reduceDIte]
    have h1 : y.1 ⊔ (m₀ ⊓ c k) = (y.1 ⊔ c k) ⊓ m₀ := by
      have hlm_m0 := hlm k hk y.1 m₀ y.2
      rw [inf_comm (c k) m₀] at hlm_m0
      exact hlm_m0.symm
    have h2 : c k ⊓ z.1 = (m₀ ⊓ c k) ⊓ z.1 := by
      calc c k ⊓ z.1 = c k ⊓ (m₀ ⊓ z.1) := by rw [inf_eq_right.mpr z.2]
        _ = (m₀ ⊓ c k) ⊓ z.1 := by ac_rfl
    calc (y.1 ⊔ (m₀ ⊓ c k)) ⊓ z.1
        = ((y.1 ⊔ c k) ⊓ m₀) ⊓ z.1 := by rw [h1]
      _ = (y.1 ⊔ c k) ⊓ (m₀ ⊓ z.1) := inf_assoc _ _ _
      _ = (y.1 ⊔ c k) ⊓ z.1 := by rw [inf_eq_right.mpr z.2]
      _ = y.1 ⊔ (c k ⊓ z.1) := hlm k hk y.1 z.1 hyz
      _ = y.1 ⊔ ((m₀ ⊓ c k) ⊓ z.1) := by rw [h2]
  have hd_eq_or_cov : ∀ i : Fin n,
      m₀ ⊓ c i.1 = m₀ ⊓ c (i.1 + 1) ∨ (m₀ ⊓ c i.1) ⋖ (m₀ ⊓ c (i.1 + 1)) := by
    intro i
    have hle : m₀ ⊓ c i.1 ≤ m₀ ⊓ c (i.1 + 1) :=
      inf_le_inf_left m₀ (hcov i.1 i.2).le
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact Or.inl heq
    · refine Or.inr ⟨hlt, fun w hw1 hw2 ↦ ?_⟩
      have hci_le_sup : c i.1 ≤ w ⊔ c i.1 := le_sup_right
      have hsup_le_ci1 : w ⊔ c i.1 ≤ c (i.1 + 1) :=
        sup_le (hw2.le.trans inf_le_right) (hcov i.1 i.2).le
      rcases (hcov i.1 i.2).eq_or_eq hci_le_sup hsup_le_ci1 with hsup | hsup
      · have hw_le : w ≤ m₀ ⊓ c i.1 :=
          le_inf (hw2.le.trans inf_le_left) (le_sup_left.trans hsup.le)
        exact hw1.not_ge hw_le
      · have hlm_i := hlm i.1 (Nat.le_of_lt i.2) w (m₀ ⊓ c (i.1 + 1)) hw2.le
        have h1 : (w ⊔ c i.1) ⊓ (m₀ ⊓ c (i.1 + 1)) = w := by
          rw [hlm_i]
          have hinf_eq : c i.1 ⊓ (m₀ ⊓ c (i.1 + 1)) = m₀ ⊓ c i.1 := by
            calc c i.1 ⊓ (m₀ ⊓ c (i.1 + 1))
                = m₀ ⊓ (c i.1 ⊓ c (i.1 + 1)) := by ac_rfl
              _ = m₀ ⊓ c i.1 := by rw [inf_eq_left.mpr (hcov i.1 i.2).le]
          rw [hinf_eq, sup_eq_left.mpr hw1.le]
        rw [hsup, inf_eq_right.mpr inf_le_right] at h1
        exact hw2.not_ge h1.le
  let strictS : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n ↦ m₀ ⊓ c i.1 < m₀ ⊓ c (i.1 + 1)
  have hstep_sub_strict : stepS ⊆ strictS := by
    intro i hi
    simp only [stepS, strictS, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    refine lt_of_le_of_ne (inf_le_inf_left m₀ (hcov i.1 i.2).le) fun heq ↦ ?_
    have hj_le_c1 : (d.joinOfIdx i : L) ≤ m₀ ⊓ c (i.1 + 1) :=
      le_inf hi (le_sup_left.trans (d.sup_eq i).le)
    rw [← heq] at hj_le_c1
    have hj_le_ci : (d.joinOfIdx i : L) ≤ c i.1 := hj_le_c1.trans inf_le_right
    exact (hcov i.1 i.2).lt.ne ((sup_eq_right.mpr hj_le_ci).symm.trans (d.sup_eq i))
  let q := strictS.card
  let embStrict : Fin q ≃o strictS := strictS.orderIsoOfFin rfl
  have hflat : ∀ {a b : ℕ}, a ≤ b → b ≤ n →
      (∀ t : Fin n, a ≤ t.1 → t.1 < b → t ∉ strictS) → m₀ ⊓ c a = m₀ ⊓ c b := by
    intro a b hab hb hno
    induction b with
    | zero => obtain rfl := Nat.eq_zero_of_le_zero hab; rfl
    | succ b ih =>
      rcases Nat.of_le_succ hab with hab' | rfl
      · have ih' := ih hab' (Nat.le_of_succ_le hb) fun t hta htb ↦
          hno t hta (Nat.lt_succ_of_lt htb)
        have hnot : (⟨b, hb⟩ : Fin n) ∉ strictS := hno ⟨b, hb⟩ hab' (Nat.lt_succ_self b)
        simp only [strictS, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        have heq_b : m₀ ⊓ c b = m₀ ⊓ c (b + 1) :=
          eq_of_le_of_not_lt (inf_le_inf_left m₀ (hcov b hb).le) hnot
        exact ih'.trans heq_b
      · rfl
  let cD : ℕ → Set.Iic m₀ := fun t ↦
    if ht : t < q then d_raw (embStrict ⟨t, ht⟩).1.1
    else ⟨m₀, le_rfl⟩
  have hcD0 : cD 0 = ⊥ := by
    apply Subtype.ext
    by_cases hq0 : 0 < q
    · simp only [cD, hq0, ↓reduceDIte]
      set idx0 := (embStrict ⟨0, hq0⟩).1
      have hno0 : ∀ t : Fin n, 0 ≤ t.1 → t.1 < idx0.1 → t ∉ strictS := by
        intro t _ hlt ht_mem
        let k := embStrict.symm ⟨t, ht_mem⟩
        have hk : (embStrict k).1 = t := congrArg Subtype.val (embStrict.apply_symm_apply _)
        have hk_lt : embStrict k < embStrict ⟨0, hq0⟩ := by
          change (embStrict k).1 < idx0
          rwa [hk]
        exact Nat.not_lt_zero k.1 (embStrict.lt_iff_lt.mp hk_lt)
      have hf := hflat (Nat.zero_le idx0.1) (Nat.le_of_lt idx0.2) hno0
      simp only [d_raw, Nat.le_of_lt idx0.2, ↓reduceDIte]
      rw [← hf, hc0, inf_bot_eq]
      rfl
    · simp only [cD, hq0, ↓reduceDIte]
      have hno_all : ∀ t : Fin n, 0 ≤ t.1 → t.1 < n → t ∉ strictS := by
        intro t _ _ ht_mem
        exact hq0 (Finset.card_pos.mpr ⟨t, ht_mem⟩)
      have hf := hflat (Nat.zero_le n) le_rfl hno_all
      rw [hc0, hcn, inf_bot_eq, inf_top_eq] at hf
      exact hf.symm
  have hcDq : cD q = ⊤ := by simp [cD]; rfl
  have hcD_cov : ∀ t < q, cD t ⋖ cD (t + 1) := by
    intro t ht
    rw [iic_covBy_iff]
    set s_t := (embStrict ⟨t, ht⟩).1
    have hs_mem : s_t ∈ strictS := (embStrict ⟨t, ht⟩).2
    have hcov_st : (m₀ ⊓ c s_t.1) ⋖ (m₀ ⊓ c (s_t.1 + 1)) := by
      rcases hd_eq_or_cov s_t with heq | hcv
      · simp only [strictS, Finset.mem_filter, Finset.mem_univ, true_and] at hs_mem
        exact absurd heq hs_mem.ne
      · exact hcv
    have h_lhs : (cD t : L) = m₀ ⊓ c s_t.1 := by
      simp [cD, ht, d_raw, s_t]
    have h_rhs : (cD (t + 1) : L) = m₀ ⊓ c (s_t.1 + 1) := by
      by_cases ht1 : t + 1 < q
      · set s_t1 := (embStrict ⟨t + 1, ht1⟩).1
        have hlt_s : s_t < s_t1 :=
          embStrict.lt_iff_lt.mpr (show (⟨t, ht⟩ : Fin q) < ⟨t + 1, ht1⟩ from Nat.lt_succ_self t)
        have hno_mid : ∀ u : Fin n, s_t.1 + 1 ≤ u.1 → u.1 < s_t1.1 → u ∉ strictS := by
          intro u hu1 hu2 hu_mem
          let k := embStrict.symm ⟨u, hu_mem⟩
          have hk : (embStrict k).1 = u := congrArg Subtype.val (embStrict.apply_symm_apply _)
          have h1 : (⟨t, ht⟩ : Fin q) < k := embStrict.lt_iff_lt.mp (by
            change s_t < (embStrict k).1; rw [hk]; exact Nat.lt_of_succ_le hu1)
          have h2 : k < (⟨t + 1, ht1⟩ : Fin q) := embStrict.lt_iff_lt.mp (by
            change (embStrict k).1 < s_t1; rw [hk]; exact hu2)
          have h1' : t < k.1 := h1
          have h2' : k.1 < t + 1 := h2
          omega
        have hf := hflat (Nat.succ_le_of_lt hlt_s) (Nat.le_of_lt s_t1.2) hno_mid
        simp only [cD, ht1, ↓reduceDIte, d_raw, Nat.le_of_lt s_t1.2, s_t1]
        exact hf.symm
      · have hno_end : ∀ u : Fin n, s_t.1 + 1 ≤ u.1 → u.1 < n → u ∉ strictS := by
          intro u hu1 _ hu_mem
          let k := embStrict.symm ⟨u, hu_mem⟩
          have hk : (embStrict k).1 = u := congrArg Subtype.val (embStrict.apply_symm_apply _)
          have h1 : (⟨t, ht⟩ : Fin q) < k := embStrict.lt_iff_lt.mp (by
            change s_t < (embStrict k).1; rw [hk]; exact Nat.lt_of_succ_le hu1)
          have h1' : t < k.1 := h1
          have h2' : k.1 < q := k.2
          omega
        have hf := hflat (Nat.succ_le_of_lt s_t.2) le_rfl hno_end
        rw [hcn, inf_top_eq] at hf
        simp only [cD, ht1, ↓reduceDIte]
        exact hf.symm
    rwa [h_lhs, h_rhs]
  have hcD_lm : ∀ t ≤ q, Order.IsLeftModular (cD t) := by
    intro t _
    by_cases ht_lt : t < q
    · simp only [cD, ht_lt, ↓reduceDIte]
      exact hd_lm _ (Nat.le_of_lt (embStrict ⟨t, ht_lt⟩).1.2)
    · simp only [cD, ht_lt, ↓reduceDIte]
      exact Order.isLeftModular_top (L := Set.Iic m₀)
  have hLM_D : Order.IsLeftModularLattice (Set.Iic m₀) := ⟨⟨q, cD, hcD0, hcDq, hcD_cov, hcD_lm⟩⟩
  let _ : Fintype (JoinIrred L) := Fintype.ofFinite _
  have hcardJD : Nat.card (JoinIrred (Set.Iic m₀)) = r := by
    have heq1 : Nat.card (JoinIrred (Set.Iic m₀)) =
        Nat.card {j : JoinIrred L // (j : L) ≤ m₀} := Nat.card_congr (iicJoinIrredEquiv m₀)
    rw [heq1]
    have heq2 : Nat.card {j : JoinIrred L // (j : L) ≤ m₀} = Nat.card stepS :=
      Nat.card_congr
        { toFun := fun j ↦ ⟨d.joinOfIdx.symm j.1, by
            simp [stepS, d.joinOfIdx.apply_symm_apply, j.2]⟩
          invFun := fun i ↦ ⟨d.joinOfIdx i.1, by
            have hi := i.2; simp only [stepS, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact hi⟩
          left_inv := fun j ↦ Subtype.ext (d.joinOfIdx.apply_symm_apply j.1)
          right_inv := fun i ↦ Subtype.ext (d.joinOfIdx.symm_apply_apply i.1) }
    rw [heq2, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hq_le_r : q ≤ r :=
    (Order.saturatedChain_length_le_card_supIrred hcD_cov).trans_eq hcardJD
  have hr_le_q : r ≤ q := Finset.card_le_card hstep_sub_strict
  have hstep_eq_strict : stepS = strictS :=
    Finset.eq_of_subset_of_card_le hstep_sub_strict hq_le_r
  have hq_eq_r : q = r := le_antisymm hq_le_r hr_le_q
  let _ : Fintype (MeetIrred (Set.Iic m₀)) := Fintype.ofFinite _
  have hge_MD : q ≤ Fintype.card (MeetIrred (Set.Iic m₀)) := by
    rw [← Nat.card_eq_fintype_card]
    exact Order.saturatedChain_length_le_card_infIrred hcD_cov
  have hMD_sub : ∀ m' : MeetIrred (Set.Iic m₀),
      ∃ i : stepS, (m'.1 : L) = m₀ ⊓ (d.meetOfIdx i.1 : L) := by
    intro m'
    set u' := Order.infIrredSucc m'.1
    have hcov_m' : (m'.1 : L) ⋖ (u' : L) := iic_covBy_iff.mp (Order.covBy_infIrredSucc m'.2)
    let P_step : ℕ → Prop := fun k ↦ k ≤ n ∧ ((m'.1 : L) ⊔ c k) ⊓ (u' : L) = (u' : L)
    have hP_step : ∃ k, P_step k := ⟨n, le_rfl, by rw [hcn, sup_top_eq, top_inf_eq]⟩
    set k := Nat.find hP_step
    have hk_spec : k ≤ n ∧ ((m'.1 : L) ⊔ c k) ⊓ (u' : L) = (u' : L) := Nat.find_spec hP_step
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by
      have h0 := hk_spec.2
      rw [hk0, hc0, sup_bot_eq, inf_eq_left.mpr hcov_m'.le] at h0
      exact hcov_m'.lt.ne h0
    let i : Fin n := ⟨k - 1, by omega⟩
    have hi_prev : ((m'.1 : L) ⊔ c i.1) ⊓ (u' : L) = (m'.1 : L) := by
      have hle1 : (m'.1 : L) ≤ ((m'.1 : L) ⊔ c i.1) ⊓ (u' : L) :=
        le_inf le_sup_left hcov_m'.le
      rcases hcov_m'.eq_or_eq hle1 inf_le_right with h1 | h1
      · exact h1
      · exfalso
        exact Nat.find_min hP_step (Nat.sub_lt hk_pos Nat.one_pos) ⟨by omega, h1⟩
    have hi_next : ((m'.1 : L) ⊔ c (i.1 + 1)) ⊓ (u' : L) = (u' : L) := by
      simpa [i, Nat.sub_add_cancel hk_pos] using hk_spec.2
    have hlm_i := hlm i.1 (Nat.le_of_lt i.2) (m'.1 : L) (u' : L) hcov_m'.le
    have hlm_i1 := hlm (i.1 + 1) (by omega) (m'.1 : L) (u' : L) hcov_m'.le
    have hnot_inf : ¬ (u' : L) ⊓ c (i.1 + 1) ≤ c i.1 := by
      intro hle
      have hle2 : c (i.1 + 1) ⊓ (u' : L) ≤ c i.1 ⊓ (u' : L) :=
        le_inf ((inf_comm _ _).le.trans hle) inf_le_right
      have heq : (m'.1 : L) ⊔ (c (i.1 + 1) ⊓ (u' : L)) ≤ (m'.1 : L) ⊔ (c i.1 ⊓ (u' : L)) :=
        sup_le_sup_left hle2 _
      rw [← hlm_i1, ← hlm_i, hi_next, hi_prev] at heq
      exact hcov_m'.lt.not_ge heq
    have hji_le_u' : (d.joinOfIdx i : L) ≤ (u' : L) :=
      (d.join_le_iff hcov i (u' : L)).mpr hnot_inf
    have hi_mem : i ∈ stepS := by
      simp [stepS, hji_le_u'.trans u'.2]
    have hnot_sup : ¬ c (i.1 + 1) ≤ (m'.1 : L) ⊔ c i.1 := by
      intro hle
      have hsup_eq : (m'.1 : L) ⊔ c (i.1 + 1) = (m'.1 : L) ⊔ c i.1 :=
        le_antisymm (sup_le le_sup_left hle) (sup_le_sup_left (hcov i.1 i.2).le _)
      rw [hsup_eq, hi_prev] at hi_next
      exact hcov_m'.lt.ne hi_next
    have hm'_le_mi : (m'.1 : L) ≤ (d.meetOfIdx i : L) :=
      (d.le_meet_iff hcov i (m'.1 : L)).mpr hnot_sup
    have hu'_not_mi : ¬ (u' : L) ≤ (d.meetOfIdx i : L) := fun hle ↦ by
      have hκ := uniquePairing_isLatticePairing hL
      have hki : uniquePairing hL (d.joinOfIdx i) = d.meetOfIdx i := by simp [hκ_eq]
      exact hκ.not_le (d.joinOfIdx i) (hki ▸ (hji_le_u'.trans hle))
    refine ⟨⟨i, hi_mem⟩, ?_⟩
    let w : Set.Iic m₀ := ⟨m₀ ⊓ (d.meetOfIdx i : L), Set.mem_Iic.mpr inf_le_left⟩
    have hm'_le_w : m'.1 ≤ w := le_inf m'.1.2 hm'_le_mi
    rcases eq_or_lt_of_le hm'_le_w with heq | hlt
    · exact congrArg Subtype.val heq
    · exfalso
      have hu'_le_w : u' ≤ w := Order.infIrredSucc_le_of_lt hlt
      exact hu'_not_mi ((Subtype.mk_le_mk.mp hu'_le_w).trans inf_le_right)
  let pickIdxD : MeetIrred (Set.Iic m₀) → stepS := fun m' ↦ (hMD_sub m').choose
  have hpickIdxD_inj : Function.Injective pickIdxD := by
    intro m₁ m₂ h
    have h' : (hMD_sub m₁).choose = (hMD_sub m₂).choose := h
    apply Subtype.ext; apply Subtype.ext
    rw [(hMD_sub m₁).choose_spec, (hMD_sub m₂).choose_spec, h']
  have hle_MD : Fintype.card (MeetIrred (Set.Iic m₀)) ≤ r := by
    have h1 := Fintype.card_le_of_injective pickIdxD hpickIdxD_inj
    rwa [Fintype.card_coe] at h1
  have hcardMD_fin : Fintype.card (MeetIrred (Set.Iic m₀)) = Fintype.card stepS := by
    rw [Fintype.card_coe]
    exact le_antisymm hle_MD (hq_eq_r.symm.trans_le hge_MD)
  have hpickIdxD_bij : Function.Bijective pickIdxD :=
    (Fintype.bijective_iff_injective_and_card pickIdxD).mpr ⟨hpickIdxD_inj, hcardMD_fin⟩
  have hcardMD : Nat.card (MeetIrred (Set.Iic m₀)) = q := by
    rw [Nat.card_eq_fintype_card, hcardMD_fin, Fintype.card_coe, hq_eq_r]
  have hExt_D : Order.IsExtremalLattice (Set.Iic m₀) :=
    (Order.isExtremalLattice_iff_exists_saturatedChain (L := Set.Iic m₀)).mpr
      ⟨q, cD, hcD0, hcDq, hcD_cov, hcardJD.trans hq_eq_r.symm, hcardMD⟩
  have hTrim_D : Order.IsTrimLattice (Set.Iic m₀) :=
    (Order.isTrimLattice_iff (L := Set.Iic m₀)).mpr ⟨hExt_D, hLM_D⟩
  have hcandD_irred : ∀ i : stepS,
      InfIrred (⟨m₀ ⊓ (d.meetOfIdx i.1 : L), Set.mem_Iic.mpr inf_le_left⟩ : Set.Iic m₀) := by
    intro i
    obtain ⟨m', hm'⟩ := hpickIdxD_bij.2 i
    have heq : m'.1 = ⟨m₀ ⊓ (d.meetOfIdx i.1 : L), Set.mem_Iic.mpr inf_le_left⟩ := by
      apply Subtype.ext
      rw [← hm', (hMD_sub m').choose_spec]
    exact heq ▸ m'.2
  let domD_equiv : {m : MeetIrred L // ((uniquePairing hL).symm m : L) ≤ m₀} ≃ stepS :=
    { toFun := fun m ↦ ⟨d.meetOfIdx.symm m.1, by
        simp only [stepS, Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : (uniquePairing hL).symm m.1 = d.joinOfIdx (d.meetOfIdx.symm m.1) := by
          simp [hκ_eq]
        rw [← h1]; exact m.2⟩
      invFun := fun i ↦ ⟨d.meetOfIdx i.1, by
        have h1 : (uniquePairing hL).symm (d.meetOfIdx i.1) = d.joinOfIdx i.1 := by
          simp [hκ_eq]
        rw [h1]
        have hi := i.2
        simp only [stepS, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact hi⟩
      left_inv := fun m ↦ Subtype.ext (d.meetOfIdx.apply_symm_apply m.1)
      right_inv := fun i ↦ Subtype.ext (d.meetOfIdx.symm_apply_apply i.1) }
  have hβ_irred : ∀ m : MeetIrred L, ((uniquePairing hL).symm m : L) ≤ m₀ →
      InfIrred (⟨m₀ ⊓ (m : L), Set.mem_Iic.mpr inf_le_left⟩ : Set.Iic m₀) := by
    intro m hm
    obtain ⟨i, hm_eq⟩ : ∃ i : stepS, d.meetOfIdx i.1 = m :=
      ⟨domD_equiv ⟨m, hm⟩, congrArg Subtype.val (domD_equiv.symm_apply_apply ⟨m, hm⟩)⟩
    have hcand_eq : (⟨m₀ ⊓ (d.meetOfIdx i.1 : L), Set.mem_Iic.mpr inf_le_left⟩ : Set.Iic m₀) =
        ⟨m₀ ⊓ (m : L), Set.mem_Iic.mpr inf_le_left⟩ := by
      apply Subtype.ext; simp [hm_eq]
    exact hcand_eq ▸ hcandD_irred i
  let _ := hTrim_U
  let _ := hTrim_D
  let hU := isUniquelyPairedLattice_of_isTrimLattice (L := Set.Ici j₀)
  let hD := isUniquelyPairedLattice_of_isTrimLattice (L := Set.Iic m₀)
  let dU := extremalChainDataOfChain hcU0 hcUn hcU_cov hcardJU hcardMU
  let dD := extremalChainDataOfChain hcD0 hcDq hcD_cov (hcardJD.trans hq_eq_r.symm) hcardMD
  have hκU_eq : uniquePairing hU = dU.joinOfIdx.symm.trans dU.meetOfIdx :=
    (eq_uniquePairing_of_isLatticePairing hU (dU.isLatticePairing_and_unique hcU_cov).1).symm
  have hκD_eq : uniquePairing hD = dD.joinOfIdx.symm.trans dD.meetOfIdx :=
    (eq_uniquePairing_of_isLatticePairing hD (dD.isLatticePairing_and_unique hcD_cov).1).symm
  refine ⟨j₀, m₀, hp, hTrim_U, hTrim_D, hout0', ⟨hα_irred, ⟨?_, ?_⟩, ?_⟩,
    ⟨hβ_irred, ⟨?_, ?_⟩, ?_⟩⟩
  · let fα : {j : JoinIrred L // j₀ ≤ (uniquePairing hL j : L)} → JoinIrred (Set.Ici j₀) :=
      fun j ↦ ⟨⟨j₀ ⊔ (j.1 : L), Set.mem_Ici.mpr le_sup_left⟩, hα_irred j.1 j.2⟩
    have hfα_surj : Function.Surjective fα := by
      intro j'
      let i := pickIdxU j'
      refine ⟨domU_equiv.symm i, Subtype.ext ?_⟩
      exact ((hJU_sub j').choose_spec).symm
    let _ : Fintype {j : JoinIrred L // j₀ ≤ (uniquePairing hL j : L)} := Fintype.ofFinite _
    have hcard_eq : Fintype.card {j : JoinIrred L // j₀ ≤ (uniquePairing hL j : L)} =
        Fintype.card (JoinIrred (Set.Ici j₀)) := by
      rw [Fintype.card_congr domU_equiv, hcardJU_fin]
    exact ((Fintype.bijective_iff_surjective_and_card fα).mpr ⟨hfα_surj, hcard_eq⟩).1
  · intro j'
    refine ⟨domU_equiv.symm (pickIdxU j'), Subtype.ext ?_⟩
    exact ((hJU_sub j').choose_spec).symm
  · intro j hj
    obtain ⟨i, hj_eq⟩ : ∃ i : Fin (n - 1), d.joinOfIdx ⟨i.1 + 1, by omega⟩ = j :=
      ⟨domU_equiv ⟨j, hj⟩, congrArg Subtype.val (domU_equiv.symm_apply_apply ⟨j, hj⟩)⟩
    set jU : JoinIrred (Set.Ici j₀) :=
      ⟨⟨j₀ ⊔ (j : L), Set.mem_Ici.mpr le_sup_left⟩, hα_irred j hj⟩
    have hjU_sup : (jU : Set.Ici j₀) ⊔ cU i.1 = cU (i.1 + 1) := by
      apply Subtype.ext
      have h1 : i.1 + 1 ≤ n := by omega
      have h2 : i.1 + 1 + 1 ≤ n := by omega
      simp only [cU, h1, h2, ↓reduceDIte]
      calc (j₀ ⊔ (j : L)) ⊔ c (i.1 + 1)
          = (j : L) ⊔ (j₀ ⊔ c (i.1 + 1)) := by ac_rfl
        _ = (j : L) ⊔ c (i.1 + 1) := by
          rw [sup_eq_right.mpr (hchain_mono (Nat.succ_le_succ (Nat.zero_le i.1)) h1)]
        _ = c (i.1 + 1 + 1) := by rw [← hj_eq]; exact d.sup_eq ⟨i.1 + 1, by omega⟩
    have hjU_idx : jU = dU.joinOfIdx i := (dU.join_eq_iff hcU_cov jU i).mp hjU_sup
    let mU : MeetIrred (Set.Ici j₀) := idxMU i
    have hmU_inf : (mU : Set.Ici j₀) ⊓ cU (i.1 + 1) = cU i.1 := by
      apply Subtype.ext
      have h1 : i.1 + 1 ≤ n := by omega
      have h2 : i.1 + 1 + 1 ≤ n := by omega
      change ((idxMU i : Set.Ici j₀) : L) ⊓ (cU (i.1 + 1) : L) = (cU i.1 : L)
      simp only [idxMU, Equiv.trans_apply, coe_iciMeetIrredEquiv_symm, idxMU_aux,
        cU, h1, h2, ↓reduceDIte]
      exact d.inf_eq ⟨i.1 + 1, by omega⟩
    have hmU_idx : mU = dU.meetOfIdx i := (dU.meet_eq_iff hcU_cov mU i).mp hmU_inf
    have hpairU : uniquePairing hU jU = mU := by
      rw [hκU_eq, hjU_idx, hmU_idx]
      simp
    have hpairL : uniquePairing hL j = d.meetOfIdx ⟨i.1 + 1, by omega⟩ := by
      have h1 := congrArg (uniquePairing hL) hj_eq.symm
      rw [h1, hκ_eq]
      simp
    rw [hpairU, hpairL]
    simp [mU, idxMU, idxMU_aux]
  · let fβ : {m : MeetIrred L // ((uniquePairing hL).symm m : L) ≤ m₀} → MeetIrred (Set.Iic m₀) :=
      fun m ↦ ⟨⟨m₀ ⊓ (m.1 : L), Set.mem_Iic.mpr inf_le_left⟩, hβ_irred m.1 m.2⟩
    have hfβ_surj : Function.Surjective fβ := by
      intro m'
      refine ⟨domD_equiv.symm (pickIdxD m'), Subtype.ext (Subtype.ext ?_)⟩
      exact ((hMD_sub m').choose_spec).symm
    let _ : Fintype {m : MeetIrred L // ((uniquePairing hL).symm m : L) ≤ m₀} := Fintype.ofFinite _
    have hcard_eq : Fintype.card {m : MeetIrred L // ((uniquePairing hL).symm m : L) ≤ m₀} =
        Fintype.card (MeetIrred (Set.Iic m₀)) := by
      rw [Fintype.card_congr domD_equiv, hcardMD_fin]
    exact ((Fintype.bijective_iff_surjective_and_card fβ).mpr ⟨hfβ_surj, hcard_eq⟩).1
  · intro m'
    refine ⟨domD_equiv.symm (pickIdxD m'), Subtype.ext (Subtype.ext ?_)⟩
    exact ((hMD_sub m').choose_spec).symm
  · intro m hm
    obtain ⟨i_step, hm_eq⟩ : ∃ i_step : stepS, d.meetOfIdx i_step.1 = m :=
      ⟨domD_equiv ⟨m, hm⟩, congrArg Subtype.val (domD_equiv.symm_apply_apply ⟨m, hm⟩)⟩
    have hi_strict : i_step.1 ∈ strictS := hstep_eq_strict ▸ i_step.2
    let t := embStrict.symm ⟨i_step.1, hi_strict⟩
    have ht_eq : (embStrict t).1 = i_step.1 :=
      congrArg Subtype.val (embStrict.apply_symm_apply _)
    have hcDt_lhs : (cD t.1 : L) = m₀ ⊓ c i_step.1.1 := by
      simp [cD, t.2, d_raw, ht_eq]
    have hcDt_rhs : (cD (t.1 + 1) : L) = m₀ ⊓ c (i_step.1.1 + 1) := by
      by_cases ht1 : t.1 + 1 < q
      · set s_t1 := (embStrict ⟨t.1 + 1, ht1⟩).1
        have hlt_s : i_step.1 < s_t1 := by
          rw [← ht_eq]
          exact embStrict.lt_iff_lt.mpr (show t < ⟨t.1 + 1, ht1⟩ from Nat.lt_succ_self t.1)
        have hno_mid : ∀ u : Fin n, i_step.1.1 + 1 ≤ u.1 → u.1 < s_t1.1 → u ∉ strictS := by
          intro u hu1 hu2 hu_mem
          let k := embStrict.symm ⟨u, hu_mem⟩
          have hk : (embStrict k).1 = u := congrArg Subtype.val (embStrict.apply_symm_apply _)
          have h1 : t < k := embStrict.lt_iff_lt.mp (by
            change (embStrict t).1 < (embStrict k).1; rw [ht_eq, hk]; exact Nat.lt_of_succ_le hu1)
          have h2 : k < (⟨t.1 + 1, ht1⟩ : Fin q) := embStrict.lt_iff_lt.mp (by
            change (embStrict k).1 < s_t1; rw [hk]; exact hu2)
          have h1' : t.1 < k.1 := h1
          have h2' : k.1 < t.1 + 1 := h2
          omega
        have hf := hflat (Nat.succ_le_of_lt hlt_s) (Nat.le_of_lt s_t1.2) hno_mid
        simp only [cD, ht1, ↓reduceDIte, d_raw, Nat.le_of_lt s_t1.2, s_t1]
        exact hf.symm
      · have hno_end : ∀ u : Fin n, i_step.1.1 + 1 ≤ u.1 → u.1 < n → u ∉ strictS := by
          intro u hu1 _ hu_mem
          let k := embStrict.symm ⟨u, hu_mem⟩
          have hk : (embStrict k).1 = u := congrArg Subtype.val (embStrict.apply_symm_apply _)
          have h1 : t < k := embStrict.lt_iff_lt.mp (by
            change (embStrict t).1 < (embStrict k).1; rw [ht_eq, hk]; exact Nat.lt_of_succ_le hu1)
          have h1' : t.1 < k.1 := h1
          have h2' : k.1 < q := k.2
          omega
        have hf := hflat (Nat.succ_le_of_lt i_step.1.2) le_rfl hno_end
        rw [hcn, inf_top_eq] at hf
        simp only [cD, ht1, ↓reduceDIte]
        exact hf.symm
    let jD : JoinIrred (Set.Iic m₀) := (iicJoinIrredEquiv m₀).symm ⟨d.joinOfIdx i_step.1, by
      have hi := i_step.2
      simp only [stepS, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi⟩
    have hjD_sup : (jD : Set.Iic m₀) ⊔ cD t.1 = cD (t.1 + 1) := by
      apply Subtype.ext
      change (((jD : Set.Iic m₀) : L)) ⊔ (cD t.1 : L) = (cD (t.1 + 1) : L)
      simp only [jD, coe_iicJoinIrredEquiv_symm]
      rw [hcDt_lhs, hcDt_rhs]
      have hj_le_m0 : (d.joinOfIdx i_step.1 : L) ≤ m₀ := by
        have hi := i_step.2
        simp only [stepS, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact hi
      have hlm_i :=
        hlm i_step.1.1 (Nat.le_of_lt i_step.1.2) (d.joinOfIdx i_step.1 : L) m₀ hj_le_m0
      calc (d.joinOfIdx i_step.1 : L) ⊔ (m₀ ⊓ c i_step.1.1)
          = (d.joinOfIdx i_step.1 : L) ⊔ (c i_step.1.1 ⊓ m₀) := by rw [inf_comm]
        _ = ((d.joinOfIdx i_step.1 : L) ⊔ c i_step.1.1) ⊓ m₀ := hlm_i.symm
        _ = c (i_step.1.1 + 1) ⊓ m₀ := by rw [d.sup_eq i_step.1]
        _ = m₀ ⊓ c (i_step.1.1 + 1) := inf_comm _ _
    have hjD_idx : jD = dD.joinOfIdx t := (dD.join_eq_iff hcD_cov jD t).mp hjD_sup
    set mD : MeetIrred (Set.Iic m₀) :=
      ⟨⟨m₀ ⊓ (m : L), Set.mem_Iic.mpr inf_le_left⟩, hβ_irred m hm⟩
    have hmD_inf : (mD : Set.Iic m₀) ⊓ cD (t.1 + 1) = cD t.1 := by
      apply Subtype.ext
      change (m₀ ⊓ (m : L)) ⊓ (cD (t.1 + 1) : L) = (cD t.1 : L)
      rw [hcDt_lhs, hcDt_rhs, ← hm_eq]
      calc (m₀ ⊓ (d.meetOfIdx i_step.1 : L)) ⊓ (m₀ ⊓ c (i_step.1.1 + 1))
          = m₀ ⊓ ((d.meetOfIdx i_step.1 : L) ⊓ c (i_step.1.1 + 1)) := by ac_rfl
        _ = m₀ ⊓ c i_step.1.1 := by rw [d.inf_eq i_step.1]
    have hmD_idx : mD = dD.meetOfIdx t := (dD.meet_eq_iff hcD_cov mD t).mp hmD_inf
    have hsymmD : (uniquePairing hD).symm mD = jD := by
      rw [hκD_eq, hmD_idx, hjD_idx]
      simp
    have hsymmL : (uniquePairing hL).symm m = d.joinOfIdx i_step.1 := by
      have h1 := congrArg (uniquePairing hL).symm hm_eq.symm
      rw [h1, hκ_eq]
      simp
    rw [hsymmD, hsymmL]
    simp [jD]

/-- Proposition 4.4 (`thm:trim_semidistrim`): every finite trim lattice is compatibly
dismantlable. -/
theorem isCompatiblyDismantlable_of_isTrimLattice {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] [Order.IsTrimLattice L] : IsCompatiblyDismantlable L := by
  suffices ∀ n : ℕ, ∀ (M : Type u) [Lattice M] [BoundedOrder M] [Finite M]
      [Order.IsTrimLattice M], Nat.card M ≤ n → IsCompatiblyDismantlable M from
    this (Nat.card L) L le_rfl
  intro n
  induction n with
  | zero =>
    intro M _ _ _ _ hcard
    let _ : Fintype M := Fintype.ofFinite M
    rw [Nat.card_eq_fintype_card] at hcard
    have : Subsingleton M := Fintype.card_le_one_iff_subsingleton.mp (hcard.trans (Nat.zero_le 1))
    exact .subsingleton M
  | succ n ih =>
    intro M _ _ _ _ hcard
    by_cases hsub : Subsingleton M
    · exact .subsingleton M
    · have : Nontrivial M := not_subsingleton_iff_nontrivial.mp hsub
      obtain ⟨j₀, m₀, hp, hTrim_U, hTrim_D, _, ⟨hαi, hαb, hαp⟩, ⟨hβi, hβb, hβp⟩⟩ :=
        isTrimLattice_dismantling_step (L := M)
      let _ := hTrim_U
      let _ := hTrim_D
      let _ : Fintype M := Fintype.ofFinite M
      let _ : Fintype (Set.Ici j₀) := Fintype.ofFinite _
      let _ : Fintype (Set.Iic m₀) := Fintype.ofFinite _
      have hcardU : Nat.card (Set.Ici j₀) ≤ n := by
        have hlt : Fintype.card (Set.Ici j₀) < Fintype.card M := by
          refine Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective ?_
          intro hsurj
          obtain ⟨⟨x, hx⟩, hx_eq⟩ := hsurj m₀
          exact hp.not_le (hx.trans hx_eq.le)
        rw [Nat.card_eq_fintype_card] at hcard ⊢
        omega
      have hcardD : Nat.card (Set.Iic m₀) ≤ n := by
        have hlt : Fintype.card (Set.Iic m₀) < Fintype.card M := by
          refine Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective ?_
          intro hsurj
          obtain ⟨⟨x, hx⟩, hx_eq⟩ := hsurj j₀
          exact hp.not_le (hx_eq ▸ hx)
        rw [Nat.card_eq_fintype_card] at hcard ⊢
        omega
      have hU_CD : IsCompatiblyDismantlable (Set.Ici j₀) := ih (Set.Ici j₀) hcardU
      have hD_CD : IsCompatiblyDismantlable (Set.Iic m₀) := ih (Set.Iic m₀) hcardD
      exact .dismantle (isUniquelyPairedLattice_of_isTrimLattice (L := M)) hp
        (isUniquelyPairedLattice_of_isTrimLattice (L := Set.Ici j₀))
        (isUniquelyPairedLattice_of_isTrimLattice (L := Set.Iic m₀))
        hU_CD hD_CD hαi hαb hαp hβi hβb hβp

end Papers.arxiv_2111_08122
