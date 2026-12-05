module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Defant, Nathan Williams, "Semidistrim
   Lattices", arXiv:2111.08122, https://arxiv.org/abs/2111.08122. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08122.SeparatingLattices

/-!
# Concrete Lattice Separations and Counterexamples for Figures 7–12

This module completes the verification of all concrete lattice separations and counterexamples in
Colin Defant and Nathan Williams, *Semidistrim Lattices* (`arXiv:2111.08122v1`), covering Figures
7–12:

- `fig7_nonprincipal_tightOrthogonalPair`: `Fig7` is semidistrim and admits a
  tight orthogonal pair $(\{j_1, j_2\}, \{j_5, j_6\})$ not of the form
  $(\mathcal{D}_L(x), \mathcal{U}_L(x))$ for any $x \in L$.
- `fig8_semidistrim_no_prime_atom_or_coatom`: `Fig8` is a 20-element
  semidistrim lattice in which no atom is join-prime and no coatom is meet-prime.
- `fig9_meetSemidistrib_not_semidistrim_rowmotion_not_bijective`: `Fig9`
  is meet-semidistributive, not semidistrim, and has non-bijective `meetSemidistribRowmotion`.
- `fig10_card_range_popDown_ne_popUp`: `Fig10` is a 6-element non-semidistrim
  lattice with $|\mathsf{Pop}^\downarrow(L)| = 2$ and $|\mathsf{Pop}^\uparrow(L)| = 1$.
- `fig11_trim_redSublattice_not_semidistrim_not_trim`: `Fig11` is a
  trim lattice containing a 7-element sublattice (`Fig11.redSublattice`) that is neither
  semidistrim, trim, nor semidistributive.
- `fig12_completelyUniquelyPaired_no_primes_not_semidistrim`:
  `Fig12` is completely uniquely paired, has no join-prime or meet-prime element, and is not
  semidistrim.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_08122

section CompletePairingValidators

/-- Boolean validator certifying `popDown` lookup table `pD` on `(Fin n, le)`. -/
@[expose] def checkPopDown (n : ℕ) (le : Fin n → Fin n → Bool) (pD : Array ℕ) : Bool :=
  finAll n fun x => finAll n fun z =>
    ((le z x && finAll n fun y => !(isCovBy n le y x) || le z y) == le z (mapIdx pD x))

/-- Boolean validator certifying `popUp` lookup table `pU` on `(Fin n, le)`. -/
@[expose] def checkPopUp (n : ℕ) (le : Fin n → Fin n → Bool) (pU : Array ℕ) : Bool :=
  finAll n fun x => finAll n fun z =>
    ((le x z && finAll n fun y => !(isCovBy n le x y) || le y z) == le (mapIdx pU x) z)

theorem popDown_eq_of_check {α : Type*} [Lattice α] [BoundedOrder α] [Finite α]
    {n : ℕ} (e : α ≃ Fin n) (le : Fin n → Fin n → Bool)
    (hLE : ∀ x y : α, x ≤ y ↔ le (e x) (e y) = true) {pD : Array ℕ}
    (hc : checkPopDown n le pD = true) (x : α) :
    e (popDown x) = mapIdx pD (e x) := by
  simp only [checkPopDown, finAll_eq_true, beq_iff_eq] at hc
  have hiff : ∀ z : α, z ≤ popDown x ↔ z ≤ e.symm (mapIdx pD (e x)) := fun z => by
    rw [le_popDown_iff, hLE z x, hLE z (e.symm _), e.apply_symm_apply, ← hc (e x) (e z)]
    simp only [Bool.and_eq_true, finAll_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff]
    refine and_congr_right fun _ => ⟨fun h yi => ?_, fun h y hyx => ?_⟩
    · by_cases hcov : isCovBy n le yi (e x) = true
      · right
        have hyx : e.symm yi ⋖ x :=
          (table_covBy_iff e le hLE _ x).mpr (by simpa [e.apply_symm_apply] using hcov)
        simpa [e.apply_symm_apply] using (hLE z (e.symm yi)).mp (h (e.symm yi) hyx)
      · left; exact hcov
    · have hcov := (table_covBy_iff e le hLE y x).mp hyx
      exact (hLE z y).mpr ((h (e y)).resolve_left (not_not.mpr hcov))
  have h_eq : popDown x = e.symm (mapIdx pD (e x)) :=
    le_antisymm ((hiff (popDown x)).mp le_rfl) ((hiff _).mpr le_rfl)
  rw [h_eq, e.apply_symm_apply]

theorem popUp_eq_of_check {α : Type*} [Lattice α] [BoundedOrder α] [Finite α]
    {n : ℕ} (e : α ≃ Fin n) (le : Fin n → Fin n → Bool)
    (hLE : ∀ x y : α, x ≤ y ↔ le (e x) (e y) = true) {pU : Array ℕ}
    (hc : checkPopUp n le pU = true) (x : α) :
    e (popUp x) = mapIdx pU (e x) := by
  simp only [checkPopUp, finAll_eq_true, beq_iff_eq] at hc
  have hiff : ∀ z : α, popUp x ≤ z ↔ e.symm (mapIdx pU (e x)) ≤ z := fun z => by
    rw [popUp_le_iff, hLE x z, hLE (e.symm _) z, e.apply_symm_apply, ← hc (e x) (e z)]
    simp only [Bool.and_eq_true, finAll_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff]
    refine and_congr_right fun _ => ⟨fun h yi => ?_, fun h y hxy => ?_⟩
    · by_cases hcov : isCovBy n le (e x) yi = true
      · right
        have hxy : x ⋖ e.symm yi :=
          (table_covBy_iff e le hLE x _).mpr (by simpa [e.apply_symm_apply] using hcov)
        simpa [e.apply_symm_apply] using (hLE (e.symm yi) z).mp (h (e.symm yi) hxy)
      · left; exact hcov
    · have hcov := (table_covBy_iff e le hLE x y).mp hxy
      exact (hLE y z).mpr ((h (e y)).resolve_left (not_not.mpr hcov))
  have h_eq : popUp x = e.symm (mapIdx pU (e x)) :=
    le_antisymm ((hiff _).mpr le_rfl) ((hiff (popUp x)).mp le_rfl)
  rw [h_eq, e.apply_symm_apply]

/-- Boolean complete-pairing relation on `(Fin n, le, bot, top)` with pop-stack tables
`(pD, pU)`. -/
@[expose] def isCompletePairRelB (n : ℕ) (le : Fin n → Fin n → Bool) (_bot _top : Fin n)
    (pD pU : Array ℕ) (x y : Fin n) : Bool :=
  isMeetBound n le x y (mapIdx pD x) &&
  finAll n (fun w => !(le y w && !(w == y)) || !(isMeetBound n le x w (mapIdx pD x))) &&
  isJoinBound n le y x (mapIdx pU y) &&
  finAll n (fun w => !(le w x && !(w == x)) || !(isJoinBound n le y w (mapIdx pU y)))

theorem isCompletelyUniquelyPaired_of_check {α : Type*} [Lattice α] [BoundedOrder α] [Finite α]
    {n : ℕ} (e : α ≃ Fin n) (le : Fin n → Fin n → Bool) (bot top : Fin n)
    (hValid : isValidLatticeTable n le bot top = true)
    (hLE : ∀ x y : α, x ≤ y ↔ le (e x) (e y) = true)
    {pD pU fwd rev : Array ℕ} {steps : ℕ}
    (hPD_chk : checkPopDown n le pD = true)
    (hPU_chk : checkPopUp n le pU = true)
    (hBip : checkUniqueBip n (fun _ => true) (fun _ => true)
      (isCompletePairRelB n le bot top pD pU) fwd rev steps = true) :
    IsCompletelyUniquelyPaired α := by
  have hPD := popDown_eq_of_check e le hLE hPD_chk
  have hPU := popUp_eq_of_check e le hLE hPU_chk
  let R : {x : α // True} → {y : α // True} → Prop := fun x y =>
    Maximal (fun z : α => popDown x.1 = x.1 ⊓ z) y.1 ∧
      Minimal (fun z : α => popUp y.1 = y.1 ⊔ z) x.1
  have hR : ∀ x y, R x y ↔ isCompletePairRelB n le bot top pD pU (e x.1) (e y.1) = true := by
    intro ⟨x, _⟩ ⟨y, _⟩
    have hinf_eq : ∀ z : α,
        popDown x = x ⊓ z ↔ isMeetBound n le (e x) (e z) (mapIdx pD (e x)) = true := fun z => by
      rw [← e.injective.eq_iff, hPD x, table_e_inf e le bot top hValid hLE x z,
        isMeetBound_iff_tableInf hValid]
    have hsup_eq : ∀ z : α,
        popUp y = y ⊔ z ↔ isJoinBound n le (e y) (e z) (mapIdx pU (e y)) = true := fun z => by
      rw [← e.injective.eq_iff, hPU y, table_e_sup e le bot top hValid hLE y z,
        isJoinBound_iff_tableSup hValid]
    simp only [R, Maximal, Minimal, hinf_eq, hsup_eq, isCompletePairRelB, Bool.and_eq_true,
      finAll_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨⟨hm1, hm2⟩, ⟨hj1, hj2⟩⟩
      refine ⟨⟨⟨hm1, fun wi => ?_⟩, hj1⟩, fun wi => ?_⟩
      · by_cases hw : le (e y) wi = true ∧ ¬ wi = e y
        · right
          refine Bool.eq_false_iff.mpr fun h_inf => ?_
          have hyw : y ≤ e.symm wi :=
            (hLE y _).mpr (by simpa [e.apply_symm_apply] using hw.1)
          have hwy : e.symm wi ≤ y :=
            hm2 (by simpa [e.apply_symm_apply] using h_inf) hyw
          have heq : e.symm wi = y := le_antisymm hwy hyw
          exact hw.2 (by simpa [e.apply_symm_apply] using congrArg e heq)
        · left
          refine Bool.eq_false_iff.mpr fun h => hw ?_
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
          refine ⟨h.1, fun heq => ?_⟩
          have hself := heq ▸ h.2
          rw [beq_self_eq_true] at hself
          exact absurd hself (by decide)
      · by_cases hw : le wi (e x) = true ∧ ¬ wi = e x
        · right
          refine Bool.eq_false_iff.mpr fun h_sup => ?_
          have hwx : e.symm wi ≤ x :=
            (hLE _ x).mpr (by simpa [e.apply_symm_apply] using hw.1)
          have hxw : x ≤ e.symm wi :=
            hj2 (by simpa [e.apply_symm_apply] using h_sup) hwx
          have heq : e.symm wi = x := le_antisymm hwx hxw
          exact hw.2 (by simpa [e.apply_symm_apply] using congrArg e heq)
        · left
          refine Bool.eq_false_iff.mpr fun h => hw ?_
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
          refine ⟨h.1, fun heq => ?_⟩
          have hself := heq ▸ h.2
          rw [beq_self_eq_true] at hself
          exact absurd hself (by decide)
    · rintro ⟨⟨⟨hm1, hm2⟩, hj1⟩, hj2⟩
      refine ⟨⟨hm1, fun w h_inf hyw => ?_⟩, ⟨hj1, fun w h_sup hwx => ?_⟩⟩
      · by_contra hnot
        have hneB : (e w == e y) = false :=
          Bool.eq_false_iff.mpr fun h => hnot (e.injective (beq_iff_eq.mp h)).le
        have hywB := (hLE y w).mp hyw
        rcases hm2 (e w) with hbad | hbad
        · rw [hywB, hneB] at hbad; exact absurd hbad (by decide)
        · rw [h_inf] at hbad; exact absurd hbad (by decide)
      · by_contra hnot
        have hneB : (e w == e x) = false :=
          Bool.eq_false_iff.mpr fun h => hnot (e.injective (beq_iff_eq.mp h)).symm.le
        have hwxB := (hLE w x).mp hwx
        rcases hj2 (e w) with hbad | hbad
        · rw [hwxB, hneB] at hbad; exact absurd hbad (by decide)
        · rw [h_sup] at hbad; exact absurd hbad (by decide)
  obtain ⟨κ₀, hκ₀_rel, _, _, hκ₀_uniq⟩ := existsUnique_equiv_of_checkUniqueBip e
    (fun _ => ⟨fun _ => rfl, fun _ => trivial⟩)
    (fun _ => ⟨fun _ => rfl, fun _ => trivial⟩) hR hBip
  let uEqv : {x : α // True} ≃ α := Equiv.subtypeUnivEquiv fun _ => trivial
  let κ : α ≃ α := uEqv.symm.trans (κ₀.trans uEqv)
  have hκ_pair : IsCompleteLatticePairing κ := by
    rw [isCompleteLatticePairing_def]
    intro x
    refine ⟨(hκ₀_rel ⟨x, trivial⟩).1, ?_⟩
    set z := κ.symm x
    have hz : κ z = x := κ.apply_symm_apply x
    have h2 := (hκ₀_rel ⟨z, trivial⟩).2
    simpa [κ, uEqv, z, hz] using h2
  rw [isCompletelyUniquelyPaired_def]
  refine ⟨κ, hκ_pair, fun lam hlam => ?_⟩
  dsimp only at hlam
  rw [isCompleteLatticePairing_def] at hlam
  let lam₀ : {x : α // True} ≃ {y : α // True} := uEqv.trans (lam.trans uEqv.symm)
  have hlam₀_rel : ∀ x, R x (lam₀ x) := fun ⟨x, _⟩ => by
    refine ⟨(hlam x).1, ?_⟩
    have h2 := (hlam (lam x)).2
    rw [lam.symm_apply_apply] at h2
    exact h2
  have heq₀ : lam₀ = κ₀ := hκ₀_uniq lam₀ hlam₀_rel
  ext x
  exact congrArg (fun f : {x : α // True} ≃ {y : α // True} => (f ⟨x, trivial⟩).1) heq₀

end CompletePairingValidators

/-! ### Concrete Separations and Counterexamples for Figures 7–12 -/

section Separations7To12

private def fig7Cert : DismantleCert 10 :=
  .step 0 9 1 2 #[0, 2, 3, 4, 5, 0, 0, 8, 7, 0] #[0, 0, 1, 2, 3, 4, 0, 8, 7, 0]
    (.step 1 9 3 4 #[0, 0, 0, 4, 5, 3, 0, 8, 7, 0] #[0, 0, 0, 5, 3, 4, 0, 8, 7, 0]
      (.step 3 9 5 3 #[0, 0, 0, 0, 0, 3, 5, 8, 7, 0] #[0, 0, 0, 5, 0, 6, 0, 8, 7, 0]
        (.step 5 9 6 5 #[0, 0, 0, 0, 0, 0, 5, 8, 7, 0] #[0, 0, 0, 0, 0, 6, 0, 8, 7, 0]
          (.step 6 9 7 8 #[0, 0, 0, 0, 0, 0, 0, 8, 7, 0] #[0, 0, 0, 0, 0, 0, 0, 8, 7, 0]
            (.step 7 9 9 7 #[0, 0, 0, 0, 0, 0, 0, 0, 0, 7] #[0, 0, 0, 0, 0, 0, 0, 9, 0, 0]
              (.leaf 9) (.leaf 7))
            (.step 6 8 8 6 #[0, 0, 0, 0, 0, 0, 0, 0, 6, 0] #[0, 0, 0, 0, 0, 0, 8, 0, 0, 0]
              (.leaf 8) (.leaf 6)))
          (.leaf 5))
        (.leaf 3))
      (.step 1 4 4 1 #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0] #[0, 4, 0, 0, 0, 0, 0, 0, 0, 0]
        (.leaf 4) (.leaf 1)))
    (.step 0 2 2 0 #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0] #[2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      (.leaf 2) (.leaf 0))

private theorem fig7_supIrred (x : Fig7)
    (h : isJoinIrredIcc 10 Fig7.leBool 0 9 x.val = true) : SupIrred x :=
  (supIrred_iff_isJoinIrredIcc_bot_top Fig7.equivFin Fig7.leBool 0 9 Fig7.valid Fig7.le_iff x).mpr h

/-- **Figure 7**: `Fig7` is semidistrim and admits a tight orthogonal pair
$(\{j_1, j_2\}, \{j_5, j_6\})$ that is not of the form $(\mathcal{D}_L(x), \mathcal{U}_L(x))$ for
any $x \in L$. -/
theorem fig7_nonprincipal_tightOrthogonalPair :
    ∃ hSD : IsSemidistrimLattice Fig7,
      ∃ X Y : Set (JoinIrred Fig7),
        IsTightOrthogonalPair (galoisGraph hSD.isUniquelyPairedLattice) X Y ∧
        ∀ x : Fig7,
          (downLabels hSD.isOverlappingLattice x, upLabels hSD.isOverlappingLattice x) ≠
            (X, Y) := by
  have hSD : IsSemidistrimLattice Fig7 :=
    isSemidistrimLattice_of_cert Fig7.equivFin Fig7.leBool 0 9 1 2 Fig7.valid Fig7.le_iff
      (steps := 2) (hc := (rfl : checkDismantleCert 10 Fig7.leBool 0 9 2 fig7Cert = true)) rfl
  obtain ⟨hUP0, hFwd0, _⟩ := isUniquelyPaired_of_check Fig7.equivFin Fig7.leBool 0 9 Fig7.valid
    Fig7.le_iff (fwd := #[0, 2, 3, 4, 5, 0, 0, 8, 7, 0]) (rev := #[0, 0, 1, 2, 3, 4, 0, 8, 7, 0])
    (steps := 2) rfl
  have hUP_eq : hSD.isUniquelyPairedLattice = hUP0 := Subsingleton.elim _ _
  have hJI := supIrred_iff_isJoinIrredIcc_bot_top Fig7.equivFin Fig7.leBool 0 9 Fig7.valid
    Fig7.le_iff
  let j₁ : JoinIrred Fig7 := ⟨⟨1⟩, fig7_supIrred ⟨1⟩ rfl⟩
  let j₂ : JoinIrred Fig7 := ⟨⟨2⟩, fig7_supIrred ⟨2⟩ rfl⟩
  let j₃ : JoinIrred Fig7 := ⟨⟨3⟩, fig7_supIrred ⟨3⟩ rfl⟩
  let j₄ : JoinIrred Fig7 := ⟨⟨4⟩, fig7_supIrred ⟨4⟩ rfl⟩
  let j₅ : JoinIrred Fig7 := ⟨⟨8⟩, fig7_supIrred ⟨8⟩ rfl⟩
  let j₆ : JoinIrred Fig7 := ⟨⟨7⟩, fig7_supIrred ⟨7⟩ rfl⟩
  have hG : ∀ u v : JoinIrred Fig7,
      (galoisGraph hSD.isUniquelyPairedLattice).Adj u v ↔
        Fig7.leBool u.1.val (mapIdx #[0, 2, 3, 4, 5, 0, 0, 8, 7, 0] v.1.val) = false ∧
          u.1.val ≠ v.1.val := fun u v => by
    rw [galoisGraph_adj, hUP_eq]
    have h1 : ((u : Fig7) ≤ uniquePairing hUP0 v) ↔
        Fig7.leBool u.1.val (mapIdx #[0, 2, 3, 4, 5, 0, 0, 8, 7, 0] v.1.val) = true := by
      rw [Fig7.le_iff]
      change Fig7.leBool u.1.val (Fig7.equivFin (uniquePairing hUP0 v : Fig7)) = true ↔ _
      rw [hFwd0 v]; rfl
    rw [h1, Bool.not_eq_true]
    exact and_congr_right fun _ =>
      ⟨fun h heq => h (Subtype.ext (Fig7.ext heq)),
       fun h heq => h (congrArg (fun z => z.1.val) heq)⟩
  have hExhaust : ∀ j : JoinIrred Fig7,
      j = j₁ ∨ j = j₂ ∨ j = j₃ ∨ j = j₄ ∨ j = j₅ ∨ j = j₆ := fun ⟨⟨val⟩, hj⟩ => by
    have hjB : isJoinIrredIcc 10 Fig7.leBool 0 9 val = true := (hJI ⟨val⟩).mp hj
    fin_cases val
    · exact absurd hjB (by decide)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact absurd hjB (by decide)
    · exact absurd hjB (by decide)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact absurd hjB (by decide)
  let X : Set (JoinIrred Fig7) := {j₁, j₂}
  let Y : Set (JoinIrred Fig7) := {j₅, j₆}
  have hneJ : ∀ u v : JoinIrred Fig7, u.1.val ≠ v.1.val → u ≠ v :=
    fun _ _ h heq => h (congrArg (fun z => z.1.val) heq)
  refine ⟨hSD, X, Y, ?_, fun x h_eq => ?_⟩
  · have hOrth : IsOrthogonalPair (galoisGraph hSD.isUniquelyPairedLattice) X Y :=
      { disjoint := Set.disjoint_left.mpr (by
          rintro u (rfl | rfl) (h | h) <;>
            exact absurd (congrArg (fun z => z.1.val) h) (by decide))
        indep_left := by
          rintro u (rfl | rfl) v (rfl | rfl) hne hadj
          · exact hne rfl
          · rw [hG] at hadj; exact absurd hadj.1 (by decide)
          · rw [hG] at hadj; exact absurd hadj.1 (by decide)
          · exact hne rfl
        indep_right := by
          rintro u (rfl | rfl) v (rfl | rfl) hne hadj
          · exact hne rfl
          · rw [hG] at hadj; exact absurd hadj.1 (by decide)
          · rw [hG] at hadj; exact absurd hadj.1 (by decide)
          · exact hne rfl
        no_cross_edge := by
          rintro u (rfl | rfl) v (rfl | rfl) hadj <;>
            (rw [hG] at hadj; exact absurd hadj.1 (by decide)) }
    refine ⟨hOrth, fun j hj_not => ?_, fun j j' hadj hj_not hj'_X => ?_,
      fun j j' hadj hj_not hj'_Y => ?_⟩
    · rcases hExhaust j with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (Or.inl (Or.inl rfl)) hj_not
      · exact absurd (Or.inl (Or.inr rfl)) hj_not
      · refine ⟨fun hO => hO.indep_left (Or.inl (Or.inr rfl)) (Or.inr rfl)
            (hneJ _ _ (by decide)) ((hG j₂ j₃).mpr (by decide)),
          fun hO => hO.no_cross_edge (Or.inr rfl) (Or.inr rfl) ((hG j₂ j₃).mpr (by decide))⟩
      · refine ⟨fun hO => hO.indep_left (Or.inr rfl) (Or.inl (Or.inl rfl))
            (hneJ _ _ (by decide)) ((hG j₄ j₁).mpr (by decide)),
          fun hO => hO.indep_right (Or.inl (Or.inl rfl)) (Or.inr rfl)
            (hneJ _ _ (by decide)) ((hG j₅ j₄).mpr (by decide))⟩
      · exact absurd (Or.inr (Or.inl rfl)) hj_not
      · exact absurd (Or.inr (Or.inr rfl)) hj_not
    · rcases hExhaust j with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (Or.inl (Or.inl rfl)) hj_not
      · exact absurd (Or.inl (Or.inr rfl)) hj_not
      · rcases hj'_X with rfl | rfl
        · intro hO
          exact hO.indep_left (Or.inl ⟨Or.inr rfl, hneJ _ _ (by decide)⟩) (Or.inr rfl)
            (hneJ _ _ (by decide)) ((hG j₂ j₃).mpr (by decide))
        · rw [hG] at hadj; exact absurd hadj.1 (by decide)
      · rcases hj'_X with rfl | rfl
        · intro hO
          exact hO.indep_left (Or.inr rfl) (Or.inl ⟨Or.inr rfl, hneJ _ _ (by decide)⟩)
            (hneJ _ _ (by decide)) ((hG j₄ j₂).mpr (by decide))
        · intro hO
          exact hO.indep_left (Or.inr rfl) (Or.inl ⟨Or.inl rfl, hneJ _ _ (by decide)⟩)
            (hneJ _ _ (by decide)) ((hG j₄ j₁).mpr (by decide))
      · exact absurd (Or.inr (Or.inl rfl)) hj_not
      · exact absurd (Or.inr (Or.inr rfl)) hj_not
    · rcases hExhaust j with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (Or.inl (Or.inl rfl)) hj_not
      · exact absurd (Or.inl (Or.inr rfl)) hj_not
      · intro hO
        exact hO.no_cross_edge (Or.inr rfl) (Or.inr rfl) ((hG j₂ j₃).mpr (by decide))
      · rcases hj'_Y with rfl | rfl
        · intro hO
          exact hO.indep_right (Or.inl ⟨Or.inr rfl, hneJ _ _ (by decide)⟩) (Or.inr rfl)
            (hneJ _ _ (by decide)) ((hG j₆ j₄).mpr (by decide))
        · intro hO
          exact hO.indep_right (Or.inl ⟨Or.inl rfl, hneJ _ _ (by decide)⟩) (Or.inr rfl)
            (hneJ _ _ (by decide)) ((hG j₅ j₄).mpr (by decide))
      · exact absurd (Or.inr (Or.inl rfl)) hj_not
      · exact absurd (Or.inr (Or.inr rfl)) hj_not
  · injection h_eq with hD hU
    have hx_eq : x = ⟨5⟩ := by
      rw [← sup_downLabels_eq hSD.isOverlappingLattice x, hD]
      refine le_antisymm (joinOfIrredSet_le_iff.mpr ?_) ?_
      · rintro j (rfl | rfl) <;> exact (Fig7.le_iff _ _).mpr (by decide)
      · have h12 : (⟨5⟩ : Fig7) = (j₁ : Fig7) ⊔ (j₂ : Fig7) :=
          Fig7.equivFin.injective (by
            rw [table_e_sup Fig7.equivFin Fig7.leBool 0 9 Fig7.valid Fig7.le_iff]
            exact (isJoinBound_iff_tableSup Fig7.valid).mp (by decide))
        rw [h12]
        exact sup_le (le_joinOfIrredSet (Or.inl rfl)) (le_joinOfIrredSet (Or.inr rfl))
    subst hx_eq
    have hj6_U : j₆ ∈ upLabels hSD.isOverlappingLattice (⟨5⟩ : Fig7) := hU.symm ▸ Or.inr rfl
    obtain ⟨y, hy_cov, _, hj6_y⟩ := mem_upLabels_iff.mp hj6_U
    have hyB : isCovBy 10 Fig7.leBool 5 y.val = true :=
      (table_covBy_iff Fig7.equivFin Fig7.leBool Fig7.le_iff ⟨5⟩ y).mp hy_cov
    have hchk : (finAll 10 fun yi => !(isCovBy 10 Fig7.leBool 5 yi) || !(Fig7.leBool 7 yi)) =
        true := rfl
    simp only [finAll_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff] at hchk
    exact (hchk y.val).resolve_left (not_not.mpr hyB) ((Fig7.le_iff ⟨7⟩ y).mp hj6_y)

private def fig8Cert : DismantleCert 20 :=
  .step 0 10 6 8 #[0, 5, 4, 7, 3, 6, 8, 0, 0, 0, 0, 0, 0, 14, 12, 11, 15, 13, 16, 9]
    #[0, 0, 0, 4, 2, 1, 5, 3, 6, 19, 0, 15, 14, 17, 13, 16, 18, 0, 0, 0]
    (.step 6 10 9 6 #[0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 14, 12, 11, 15, 13, 16, 9]
      #[0, 0, 0, 0, 0, 0, 9, 0, 0, 19, 0, 15, 14, 17, 13, 16, 18, 0, 0, 0]
      (.step 9 10 18 16 #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 12, 11, 15, 13, 16, 9]
        #[0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 15, 14, 17, 13, 16, 18, 0, 0, 0]
        (.step 18 10 15 11 #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 14, 12, 11, 0, 13, 0, 0]
          #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 14, 17, 13, 12, 0, 0, 0, 0]
          (.step 15 10 10 12 #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 15, 0, 0, 0, 0, 0, 0, 0]
            #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 12, 0, 0, 0, 0] (.leaf 10)
            (.step 15 12 12 15 #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0]
              #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0]
              (.leaf 12) (.leaf 15)))
          (.step 18 11 13 14 #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 17, 0, 0, 13, 0, 0]
            #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 13, 0, 0, 14, 0, 0]
            (.step 13 11 11 13 #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0]
              #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0]
              (.leaf 11) (.leaf 13))
            (.step 18 14 14 17 #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 18, 0, 0]
              #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 17, 0] (.leaf 14)
              (.step 18 17 17 18 #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0]
                #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0]
                (.leaf 17) (.leaf 18)))))
        (.step 9 16 16 19 #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 9]
          #[0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16] (.leaf 16)
          (.step 9 19 19 9 #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9]
            #[0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
            (.leaf 19) (.leaf 9))))
      (.leaf 6))
    (.step 0 8 1 5 #[0, 5, 4, 7, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      #[0, 0, 5, 4, 2, 1, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      (.step 1 8 3 7 #[0, 0, 0, 7, 3, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
        #[0, 0, 0, 4, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
        (.step 3 8 8 3 #[0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
          #[0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (.leaf 8) (.leaf 3))
        (.step 1 7 4 1 #[0, 0, 0, 0, 1, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
          #[0, 4, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
          (.step 4 7 7 4 #[0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
            #[0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (.leaf 7) (.leaf 4))
          (.leaf 1)))
      (.step 0 5 2 0 #[0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
        #[2, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
        (.step 2 5 5 2 #[0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
          #[0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (.leaf 5) (.leaf 2))
        (.leaf 0)))

/-- **Figure 8**: `Fig8` is a 20-element semidistrim lattice in which no
atom is join-prime and no coatom is meet-prime. -/
theorem fig8_semidistrim_no_prime_atom_or_coatom :
    IsSemidistrimLattice Fig8 ∧
      (∀ a : Fig8, ⊥ ⋖ a → ¬ SupPrime a) ∧
      (∀ c : Fig8, c ⋖ ⊤ → ¬ InfPrime c) := by
  have hbot8 : (⊥ : Fig8) = ⟨0⟩ :=
    (table_symm_bot Fig8.equivFin Fig8.leBool 0 10 Fig8.valid Fig8.le_iff).symm
  have htop8 : (⊤ : Fig8) = ⟨10⟩ :=
    (table_symm_top Fig8.equivFin Fig8.leBool 0 10 Fig8.valid Fig8.le_iff).symm
  refine ⟨isSemidistrimLattice_of_cert Fig8.equivFin Fig8.leBool 0 10 6 8 Fig8.valid Fig8.le_iff
    (steps := 2) (hc := (rfl : checkDismantleCert 20 Fig8.leBool 0 10 2 fig8Cert = true)) rfl,
    fun a ha hp => ?_, fun c hc hp => ?_⟩
  · obtain ⟨m, hm⟩ := (supPrime_iff_exists_primePair a).mp hp
    have hchk : (finAll 20 fun ai => !(isCovBy 20 Fig8.leBool 0 ai) ||
        finAll 20 fun mi => !(finAll 20 fun xi =>
          (Fig8.leBool xi mi && !(Fig8.leBool ai xi)) ||
          (!(Fig8.leBool xi mi) && Fig8.leBool ai xi))) = true := rfl
    simp only [finAll_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff] at hchk
    have haB : isCovBy 20 Fig8.leBool 0 a.val = true :=
      (table_covBy_iff Fig8.equivFin Fig8.leBool Fig8.le_iff ⟨0⟩ a).mp (hbot8 ▸ ha)
    refine (hchk a.val).resolve_left (not_not.mpr haB) m.val (finAll_eq_true.mpr fun xi => ?_)
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      Bool.not_eq_true', Bool.eq_false_iff, Bool.eq_false_iff]
    rcases hm ⟨xi⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(Fig8.le_iff ⟨xi⟩ m).mp h1, (Fig8.le_iff a ⟨xi⟩).not.mp h2⟩
    · exact Or.inr ⟨(Fig8.le_iff ⟨xi⟩ m).not.mp h1, (Fig8.le_iff a ⟨xi⟩).mp h2⟩
  · obtain ⟨j, hj⟩ := (infPrime_iff_exists_primePair c).mp hp
    have hchk : (finAll 20 fun ci => !(isCovBy 20 Fig8.leBool ci 10) ||
        finAll 20 fun ji => !(finAll 20 fun xi =>
          (Fig8.leBool xi ci && !(Fig8.leBool ji xi)) ||
          (!(Fig8.leBool xi ci) && Fig8.leBool ji xi))) = true := rfl
    simp only [finAll_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff] at hchk
    have hcB : isCovBy 20 Fig8.leBool c.val 10 = true :=
      (table_covBy_iff Fig8.equivFin Fig8.leBool Fig8.le_iff c ⟨10⟩).mp (htop8 ▸ hc)
    refine (hchk c.val).resolve_left (not_not.mpr hcB) j.val (finAll_eq_true.mpr fun xi => ?_)
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      Bool.not_eq_true', Bool.eq_false_iff, Bool.eq_false_iff]
    rcases hj ⟨xi⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(Fig8.le_iff ⟨xi⟩ c).mp h1, (Fig8.le_iff j ⟨xi⟩).not.mp h2⟩
    · exact Or.inr ⟨(Fig8.le_iff ⟨xi⟩ c).not.mp h1, (Fig8.le_iff j ⟨xi⟩).mp h2⟩

instance : Order.IsMeetSemidistributive Fig9 :=
  isMeetSemidistributive_of_check Fig9.equivFin Fig9.leBool 0 6 Fig9.valid Fig9.le_iff rfl

/-- **Figure 9**: `Fig9` is meet-semidistributive, not semidistrim, and
its meet-semidistributive rowmotion map `meetSemidistribRowmotion` is not bijective. -/
theorem fig9_meetSemidistrib_not_semidistrim_rowmotion_not_bijective :
    Order.IsMeetSemidistributive Fig9 ∧
      ¬ IsSemidistrimLattice Fig9 ∧
      ¬ Function.Bijective (meetSemidistribRowmotion (L := Fig9)) := by
  have hnotJ : ¬ Order.IsJoinSemidistributive Fig9 :=
    not_isJoinSemidistributive_of_witness Fig9.equivFin Fig9.leBool 0 6 4 3 5 6 0 Fig9.valid
      Fig9.le_iff rfl rfl rfl rfl
  refine ⟨inferInstance, fun hSD => ?_,
    fun hbij => hnotJ (bijective_meetSemidistribRowmotion_iff.mp hbij)⟩
  exact hnotJ (isSemidistributive_iff_isMeetSemidistributive_and_isSemidistrim.mpr
    ⟨inferInstance, hSD⟩).toIsJoinSemidistributive

/-- **Figure 10**: `Fig10` is a non-semidistrim lattice with
$|\mathsf{Pop}^\downarrow(L)| = 2$ and $|\mathsf{Pop}^\uparrow(L)| = 1$. -/
theorem fig10_card_range_popDown_ne_popUp :
    Nat.card (Set.range (popDown (L := Fig10))) = 2 ∧
      Nat.card (Set.range (popUp (L := Fig10))) = 1 ∧
      ¬ IsSemidistrimLattice Fig10 := by
  have hPD := popDown_eq_of_check Fig10.equivFin Fig10.leBool Fig10.le_iff
    (pD := #[0, 0, 0, 1, 1, 0]) rfl
  have hPU := popUp_eq_of_check Fig10.equivFin Fig10.leBool Fig10.le_iff
    (pU := #[5, 5, 5, 5, 5, 5]) rfl
  have hpD0 : popDown (⟨0⟩ : Fig10) = ⟨0⟩ :=
    Fig10.equivFin.injective ((hPD ⟨0⟩).trans (by decide))
  have hpD3 : popDown (⟨3⟩ : Fig10) = ⟨1⟩ :=
    Fig10.equivFin.injective ((hPD ⟨3⟩).trans (by decide))
  have hpU0 : popUp (⟨0⟩ : Fig10) = ⟨5⟩ :=
    Fig10.equivFin.injective ((hPU ⟨0⟩).trans (by decide))
  have hRangeD : Set.range (popDown (L := Fig10)) = ({⟨0⟩, ⟨1⟩} : Set Fig10) := by
    ext y
    constructor
    · rintro ⟨⟨v⟩, rfl⟩
      fin_cases v
      exacts [Or.inl (Fig10.equivFin.injective ((hPD _).trans (by decide))),
        Or.inl (Fig10.equivFin.injective ((hPD _).trans (by decide))),
        Or.inl (Fig10.equivFin.injective ((hPD _).trans (by decide))),
        Or.inr (Fig10.equivFin.injective ((hPD _).trans (by decide))),
        Or.inr (Fig10.equivFin.injective ((hPD _).trans (by decide))),
        Or.inl (Fig10.equivFin.injective ((hPD _).trans (by decide)))]
    · rintro (rfl | rfl)
      exacts [⟨⟨0⟩, hpD0⟩, ⟨⟨3⟩, hpD3⟩]
  have hRangeU : Set.range (popUp (L := Fig10)) = ({⟨5⟩} : Set Fig10) := by
    ext y
    constructor
    · rintro ⟨⟨v⟩, rfl⟩
      fin_cases v <;> exact Fig10.equivFin.injective ((hPU _).trans (by decide))
    · rintro rfl
      exact ⟨⟨0⟩, hpU0⟩
  have hCardD : Nat.card (Set.range (popDown (L := Fig10))) = 2 := by
    rw [hRangeD]
    let eqv : ({⟨0⟩, ⟨1⟩} : Set Fig10) ≃ Bool :=
      { toFun := fun x => x.1.val == 1
        invFun := fun b => if b then ⟨⟨1⟩, Or.inr rfl⟩ else ⟨⟨0⟩, Or.inl rfl⟩
        left_inv := fun ⟨x, hx⟩ => Subtype.ext (by rcases hx with rfl | rfl <;> rfl)
        right_inv := fun b => by cases b <;> rfl }
    rw [Nat.card_congr eqv]
    simp
  have hCardU : Nat.card (Set.range (popUp (L := Fig10))) = 1 := by
    rw [hRangeU]
    exact Nat.card_unique
  refine ⟨hCardD, hCardU, fun hSD => ?_⟩
  have heq := (card_rowmotion_le_eq_card_indepDominating hSD).2.1
  rw [hCardD, hCardU] at heq
  exact absurd heq (by decide)

/-- **Figure 11**: `Fig11` is trim, whereas its 7-element sublattice
`Fig11.redSublattice` is neither semidistrim, trim, nor semidistributive. -/
theorem fig11_trim_redSublattice_not_semidistrim_not_trim :
    Order.IsTrimLattice Fig11 ∧
      ¬ IsSemidistrimLattice Fig11.redSublattice ∧
      ¬ Order.IsTrimLattice Fig11.redSublattice ∧
      ¬ Order.IsSemidistributive Fig11.redSublattice := by
  have hTrim11 : Order.IsTrimLattice Fig11 :=
    isTrimLattice_of_check Fig11.equivFin Fig11.leBool 0 10 Fig11.valid Fig11.le_iff
      [0, 3, 5, 8, 9, 10] #[0, 1, 1, 1, 2, 2, 2, 3, 3, 4, 5] 5 rfl rfl rfl rfl rfl rfl
  have hCardJ : Nat.card (JoinIrred Fig11.redSublattice) = 4 := by
    rw [Nat.card_congr (joinIrredOrderIsoEquiv Fig11Red.orderIsoSublattice),
      natCard_joinIrred_eq_finCount Fig11Red.equivFin Fig11Red.leBool 0 6 Fig11Red.valid
        Fig11Red.le_iff]
    rfl
  have hCardM : Nat.card (MeetIrred Fig11.redSublattice) = 3 := by
    rw [Nat.card_congr (meetIrredOrderIsoEquiv Fig11Red.orderIsoSublattice),
      natCard_meetIrred_eq_finCount Fig11Red.equivFin Fig11Red.leBool 0 6 Fig11Red.valid
        Fig11Red.le_iff]
    rfl
  refine ⟨hTrim11, fun hSD => ?_, fun hTr => ?_, fun hSDist => ?_⟩
  · have hEq : Nat.card (JoinIrred Fig11.redSublattice) =
        Nat.card (MeetIrred Fig11.redSublattice) :=
      Nat.card_congr (uniquePairing hSD.isUniquelyPairedLattice)
    rw [hCardJ, hCardM] at hEq
    exact absurd hEq (by decide)
  · obtain ⟨k, _, _, _, _, _, hJ, hM⟩ := hTr.toIsExtremalLattice
    have hEq : Nat.card (JoinIrred Fig11.redSublattice) =
        Nat.card (MeetIrred Fig11.redSublattice) := hJ.trans hM.symm
    rw [hCardJ, hCardM] at hEq
    exact absurd hEq (by decide)
  · have hJRed : Order.IsJoinSemidistributive Fig11Red :=
      ⟨fun x y z hxy => by
        let iso := Fig11Red.orderIsoSublattice
        have h1 : iso.symm x ⊔ iso.symm y = iso.symm x ⊔ iso.symm z := by
          rw [← iso.symm.map_sup, ← iso.symm.map_sup, hxy]
        have h2 := congrArg iso
          (hSDist.toIsJoinSemidistributive.join_inf_eq _ _ _ h1)
        simpa [iso.map_sup, iso.map_inf] using h2⟩
    exact not_isJoinSemidistributive_of_witness Fig11Red.equivFin Fig11Red.leBool 0 6 5 3 4 6 0
      Fig11Red.valid Fig11Red.le_iff rfl rfl rfl rfl hJRed

/-! ### Figure 12: Completely uniquely paired lattice with no primes (17 elements) -/

/-- Seventeen-element completely uniquely paired lattice with no join-prime or meet-prime
elements. -/
@[ext]
structure Fig12 where
  /-- Underlying `Fin 17` index (representing vertices $1, \dots, 9$ shifted by $-1$ and
  $11, \dots, 18$ shifted by $-2$). -/
  val : Fin 17
  deriving DecidableEq

namespace Fig12

/-- Hasse cover edges of `Fig12` (mapping $1, \dots, 9 \mapsto 0..8$ and $11, \dots, 18 \mapsto
9..16$). -/
@[expose] def edges : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6), (3, 8), (3, 9), (4, 7),
   (5, 7), (6, 13), (7, 8), (8, 11), (8, 13), (9, 14), (10, 14), (11, 10),
   (11, 12), (12, 15), (13, 15), (14, 16), (15, 16)]
/-- Precomputed row-bitmask table of the partial order on `Fig12`. -/
@[expose] def rows : Array ℕ :=
  #[131071, 130970, 130532, 130824, 130448, 130464, 106560, 130432, 130304,
    82432, 82944, 121856, 102400, 106496, 81920, 98304, 65536]
/-- Boolean partial-order lookup on `Fin 17` for `Fig12`. -/
@[expose] def leBool (i j : Fin 17) : Bool := rowMaskLe rows i j
/-- Certificate that `Fig12` satisfies the bounded lattice axioms. -/
theorem valid : isValidLatticeTable 17 leBool 0 16 = true := rfl
/-- Certificate that `Fig12.edges` matches the cover relation of `Fig12`. -/
theorem hasse : matchesHasseEdges 17 leBool edges = true := rfl
/-- Equivalence between `Fig12` and `Fin 17`. -/
@[expose] def equivFin : Fig12 ≃ Fin 17 := ⟨Fig12.val, Fig12.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩

instance (k : ℕ) : OfNat Fig12 k := ⟨⟨Fin.ofNat 17 k⟩⟩
instance : Fintype Fig12 := Fintype.ofEquiv (Fin 17) equivFin.symm
instance : Lattice Fig12 := latticeOfEquiv equivFin leBool 0 16 valid
instance : BoundedOrder Fig12 := boundedOrderOfEquiv equivFin leBool 0 16 valid
instance : DecidableRel (· ≤ · : Fig12 → Fig12 → Prop) := decidableLEOfEquiv equivFin leBool valid
instance : DecidableRel (· < · : Fig12 → Fig12 → Prop) := decidableLTOfEquiv equivFin leBool valid
instance : DecidableRel (· ⋖ · : Fig12 → Fig12 → Prop) :=
  decidableCovByOfEquiv equivFin leBool valid

/-- Characterization of `≤` on `Fig12` via `leBool`. -/
@[simp, grind =]
theorem le_iff (x y : Fig12) : x ≤ y ↔ leBool x.val y.val = true := Iff.rfl
/-- Exact cover relation characterization for `Fig12`. -/
theorem covBy_iff (x y : Fig12) : x ⋖ y ↔ (x.val.1, y.val.1) ∈ edges :=
  covBy_iff_ofEquiv equivFin leBool 0 16 edges valid hasse x y
/-- `Fig12` has 22 cover relations. -/
theorem card_covBy_pairs :
    (Finset.univ.filter fun p : Fig12 × Fig12 => p.1 ⋖ p.2).card = 22 := by
  rw [card_covBy_ofEquiv equivFin edges covBy_iff]; rfl
/-- `Fig12` has 17 elements. -/
theorem card : Fintype.card Fig12 = 17 := by decide

end Fig12

/-- **Figure 12**: `Fig12` is completely uniquely paired, has no
join-prime or meet-prime element, and is not semidistrim. -/
theorem fig12_completelyUniquelyPaired_no_primes_not_semidistrim :
    IsCompletelyUniquelyPaired Fig12 ∧
      (∀ x : Fig12, ¬ SupPrime x) ∧
      (∀ x : Fig12, ¬ InfPrime x) ∧
      ¬ IsSemidistrimLattice Fig12 := by
  have hCUP : IsCompletelyUniquelyPaired Fig12 :=
    isCompletelyUniquelyPaired_of_check Fig12.equivFin Fig12.leBool 0 16 Fig12.valid Fig12.le_iff
      (pD := #[0, 0, 0, 1, 1, 2, 2, 0, 1, 3, 11, 8, 11, 2, 3, 8, 11])
      (pU := #[7, 8, 13, 14, 7, 7, 13, 8, 15, 14, 14, 16, 15, 15, 16, 16, 16])
      (fwd := #[16, 5, 4, 7, 9, 6, 12, 0, 1, 10, 15, 13, 14, 2, 3, 8, 11])
      (rev := #[7, 8, 13, 14, 2, 1, 5, 3, 15, 4, 9, 16, 6, 11, 12, 10, 0])
      (steps := 2) rfl rfl rfl
  have hchk : (finAll 17 fun ji => finAll 17 fun mi => !(finAll 17 fun xi =>
      (Fig12.leBool xi mi && !(Fig12.leBool ji xi)) ||
      (!(Fig12.leBool xi mi) && Fig12.leBool ji xi))) = true := rfl
  simp only [finAll_eq_true, Bool.not_eq_true', Bool.eq_false_iff] at hchk
  have hnoPair : ∀ j m : Fig12, ¬ ∀ x : Fig12, (x ≤ m ∧ ¬ j ≤ x) ∨ (¬ x ≤ m ∧ j ≤ x) :=
    fun j m h => hchk j.val m.val (finAll_eq_true.mpr fun xi => by
      rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        Bool.not_eq_true', Bool.eq_false_iff, Bool.eq_false_iff]
      rcases h ⟨xi⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(Fig12.le_iff ⟨xi⟩ m).mp h1, (Fig12.le_iff j ⟨xi⟩).not.mp h2⟩
      · exact Or.inr ⟨(Fig12.le_iff ⟨xi⟩ m).not.mp h1, (Fig12.le_iff j ⟨xi⟩).mp h2⟩)
  have hnoSup : ∀ x : Fig12, ¬ SupPrime x := fun x hx => by
    obtain ⟨m, hm⟩ := (supPrime_iff_exists_primePair x).mp hx
    exact hnoPair x m hm
  have hnoInf : ∀ x : Fig12, ¬ InfPrime x := fun x hx => by
    obtain ⟨j, hj⟩ := (infPrime_iff_exists_primePair x).mp hx
    exact hnoPair j x hj
  refine ⟨hCUP, hnoSup, hnoInf, fun hSD => ?_⟩
  have : Nontrivial Fig12 := ⟨0, 16, by decide⟩
  obtain ⟨j₀, _, hd⟩ := hSD.isCompatiblyDismantlable.exists_isDismantlingPair
  exact hnoSup j₀ hd.primePair.supPrime

end Separations7To12

end Papers.arxiv_2111_08122
