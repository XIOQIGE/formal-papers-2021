module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahbaz Ali, Raúl M. Falcón, Muhammad
   Khalid Mahmood, "Local fractional metric dimension of rotationally symmetric planar graphs
   arisen from planar chorded cycles", arXiv:2105.07808 (v1), https://arxiv.org/abs/2105.07808.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07808.Coalescence
public import Papers.arxiv_2105_07808.PeriodicStrip

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Periodic-Strip Representations for Cyclic Edge Coalescence of Orders Five and Six

Formalizes the strip coordinate embeddings (`pentEmbed`, `hexEmbed`), strip-step predicates
(`pentStep`, `hexStep`), and graph isomorphisms $\mathcal{G}^m(G) \simeq
\mathrm{periodicStripGraph}(\mathrm{step}\ G, m)$ (`rotSymmFiveIsoStrip`, `rotSymmSixIsoStrip`)
for Section 3 (``) and Section 4 (``) of Shahbaz Ali, Raúl M.
Falcón, and Muhammad Khalid Mahmood, *"Local fractional metric dimension of rotationally symmetric
planar graphs arisen from planar chorded cycles"*, `arXiv:2105.07808v1`, with standard Lean axioms.

## Main declarations

* `pentEmbed`, `pentStep`, `pentStep_abs_le_one`, `isSymmStep_pentStep`, `rotSymmFiveIsoStrip`,
  `rotSymmFiveIsoStrip_mk`.
* `hexEmbed`, `hexStep`, `hexStep_abs_le_one`, `isSymmStep_hexStep`, `rotSymmSixIsoStrip`,
  `rotSymmSixIsoStrip_mk`.

## Source correspondence

* `` (`main.tex` lines 168--205) and `` (`main.tex` lines
  274--467): periodic-strip representations for rotationally symmetric coalesced graphs of base
  orders $n = 5$ and $n = 6$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_07808

/-! ### Periodic-Strip Representations for Order `5` and `6` -/

section StripRepresentations

private def stripEmbed {n : ℕ} (hn : 5 ≤ n) (i : Fin n) : ℤ × Fin (n - 2) :=
  if i.val = 0 then (0, ⟨0, by omega⟩)
  else if i.val = 1 then (1, ⟨n - 3, by omega⟩)
  else if i.val = 2 then (1, ⟨n - 4, by omega⟩)
  else (0, ⟨i.val - 2, by omega⟩)

private lemma stripEmbed_fst_bounds {n : ℕ} (hn : 5 ≤ n) (i : Fin n) :
    0 ≤ (stripEmbed hn i).1 ∧ (stripEmbed hn i).1 ≤ 1 := by
  dsimp [stripEmbed]; split_ifs <;> omega

private lemma stripEmbed_injective {n : ℕ} (hn : 5 ≤ n) : Function.Injective (stripEmbed hn) := by
  intro i j hij
  have h1 := congrArg Prod.fst hij; have h2 := congrArg (fun x ↦ x.2.val) hij
  dsimp [stripEmbed] at h1 h2; ext; split_ifs at h1 h2 <;> dsimp at h1 h2 <;> omega

private lemma step_abs_le_one_of_embed {n : ℕ} (hn : 5 ≤ n) (i j : Fin n) :
    |(stripEmbed hn j).1 - (stripEmbed hn i).1| ≤ 1 := by
  have := stripEmbed_fst_bounds hn i; have := stripEmbed_fst_bounds hn j
  exact abs_le.mpr ⟨by omega, by omega⟩

private lemma isSymmStep_of_embed {n : ℕ} (hn : 5 ≤ n) (G : SimpleGraph (Fin n))
    (step : Fin (n - 2) → Fin (n - 2) → ℤ → Prop)
    (hiff : ∀ a b δ, step a b δ ↔
      ∃ i j : Fin n, G.Adj i j ∧ (stripEmbed hn i).2 = a ∧ (stripEmbed hn j).2 = b ∧
        (stripEmbed hn j).1 - (stripEmbed hn i).1 = δ) : IsSymmStep step := by
  refine (isSymmStep_iff step).mpr ⟨fun a b δ ↦ ⟨?_, ?_⟩, fun a h ↦ ?_⟩
  · rw [hiff, hiff]; rintro ⟨i, j, hadj, rfl, rfl, rfl⟩; exact ⟨j, i, hadj.symm, rfl, rfl, by ring⟩
  · rw [hiff, hiff]; rintro ⟨i, j, hadj, rfl, rfl, h⟩
    exact ⟨j, i, hadj.symm, rfl, rfl, by linarith⟩
  · obtain ⟨i, j, hadj, hi, hj, hδ⟩ := (hiff _ _ _).mp h
    exact hadj.ne (stripEmbed_injective hn (Prod.ext (by omega) (hi.trans hj.symm)))

/-- Local strip coordinate embedding of a $5$-vertex copy into `ℤ × Fin 3`. -/
@[expose] def pentEmbed : Fin 5 → ℤ × Fin 3
  | ⟨0, _⟩ => (0, 0) | ⟨1, _⟩ => (1, 2) | ⟨2, _⟩ => (1, 1) | ⟨3, _⟩ => (0, 1) | ⟨4, _⟩ => (0, 2)

private lemma pentEmbed_eq_stripEmbed (i : Fin 5) : pentEmbed i = stripEmbed (by decide) i := by
  fin_cases i <;> rfl

/-- Strip step predicate on `Fin 3` induced by a $5$-vertex graph `G` under cyclic coalescence. -/
@[expose] def pentStep (G : SimpleGraph (Fin 5)) (a b : Fin 3) (δ : ℤ) : Prop :=
  ∃ i j : Fin 5, G.Adj i j ∧ (pentEmbed i).2 = a ∧ (pentEmbed j).2 = b ∧
    (pentEmbed j).1 - (pentEmbed i).1 = δ

lemma pentStep_def (G : SimpleGraph (Fin 5)) (a b : Fin 3) (δ : ℤ) :
    pentStep G a b δ = (∃ i j : Fin 5, G.Adj i j ∧ (pentEmbed i).2 = a ∧ (pentEmbed j).2 = b ∧
      (pentEmbed j).1 - (pentEmbed i).1 = δ) := by rfl

@[simp, grind =]
lemma pentStep_iff (G : SimpleGraph (Fin 5)) (a b : Fin 3) (δ : ℤ) :
    pentStep G a b δ ↔ ∃ i j : Fin 5, G.Adj i j ∧ (pentEmbed i).2 = a ∧ (pentEmbed j).2 = b ∧
      (pentEmbed j).1 - (pentEmbed i).1 = δ := Iff.rfl

instance instDecidablePentStep (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj]
    (a b : Fin 3) (δ : ℤ) : Decidable (pentStep G a b δ) :=
  decidable_of_iff' _ (pentStep_iff G a b δ)

lemma pentStep_abs_le_one {G : SimpleGraph (Fin 5)} (a b : Fin 3) (δ : ℤ)
    (h : pentStep G a b δ) : |δ| ≤ 1 := by
  obtain ⟨i, j, _, _, _, rfl⟩ := h; rw [pentEmbed_eq_stripEmbed, pentEmbed_eq_stripEmbed]
  exact step_abs_le_one_of_embed (by decide) i j

theorem isSymmStep_pentStep (G : SimpleGraph (Fin 5)) : IsSymmStep (pentStep G) :=
  isSymmStep_of_embed (by decide) G (pentStep G) fun _ _ _ ↦ by
    simp only [pentStep_iff, pentEmbed_eq_stripEmbed]

instance instDecidableRelPeriodicStripPentAdj (G : SimpleGraph (Fin 5)) (m : ℕ)
    [DecidableRel G.Adj] : DecidableRel (periodicStripGraph (pentStep G) m).Adj :=
  fun x y ↦ decidable_of_iff' _ (periodicStripGraph_adj_iff_three pentStep_abs_le_one x y)

/-- Local strip coordinate embedding of a $6$-vertex copy into `ℤ × Fin 4`. -/
@[expose] def hexEmbed : Fin 6 → ℤ × Fin 4
  | ⟨0, _⟩ => (0, 0) | ⟨1, _⟩ => (1, 3) | ⟨2, _⟩ => (1, 2)
  | ⟨3, _⟩ => (0, 1) | ⟨4, _⟩ => (0, 2) | ⟨5, _⟩ => (0, 3)

private lemma hexEmbed_eq_stripEmbed (i : Fin 6) : hexEmbed i = stripEmbed (by decide) i := by
  fin_cases i <;> rfl

/-- Strip step predicate on `Fin 4` induced by a $6$-vertex graph `G` under cyclic coalescence. -/
@[expose] def hexStep (G : SimpleGraph (Fin 6)) (a b : Fin 4) (δ : ℤ) : Prop :=
  ∃ i j : Fin 6, G.Adj i j ∧ (hexEmbed i).2 = a ∧ (hexEmbed j).2 = b ∧
    (hexEmbed j).1 - (hexEmbed i).1 = δ

lemma hexStep_def (G : SimpleGraph (Fin 6)) (a b : Fin 4) (δ : ℤ) :
    hexStep G a b δ = (∃ i j : Fin 6, G.Adj i j ∧ (hexEmbed i).2 = a ∧ (hexEmbed j).2 = b ∧
      (hexEmbed j).1 - (hexEmbed i).1 = δ) := by rfl

@[simp, grind =]
lemma hexStep_iff (G : SimpleGraph (Fin 6)) (a b : Fin 4) (δ : ℤ) :
    hexStep G a b δ ↔ ∃ i j : Fin 6, G.Adj i j ∧ (hexEmbed i).2 = a ∧ (hexEmbed j).2 = b ∧
      (hexEmbed j).1 - (hexEmbed i).1 = δ := Iff.rfl

instance instDecidableHexStep (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (a b : Fin 4) (δ : ℤ) : Decidable (hexStep G a b δ) :=
  decidable_of_iff' _ (hexStep_iff G a b δ)

lemma hexStep_abs_le_one {G : SimpleGraph (Fin 6)} (a b : Fin 4) (δ : ℤ)
    (h : hexStep G a b δ) : |δ| ≤ 1 := by
  obtain ⟨i, j, _, _, _, rfl⟩ := h; rw [hexEmbed_eq_stripEmbed, hexEmbed_eq_stripEmbed]
  exact step_abs_le_one_of_embed (by decide) i j

theorem isSymmStep_hexStep (G : SimpleGraph (Fin 6)) : IsSymmStep (hexStep G) :=
  isSymmStep_of_embed (by decide) G (hexStep G) fun _ _ _ ↦ by
    simp only [hexStep_iff, hexEmbed_eq_stripEmbed]

instance instDecidableRelPeriodicStripHexAdj (G : SimpleGraph (Fin 6)) (m : ℕ)
    [DecidableRel G.Adj] : DecidableRel (periodicStripGraph (hexStep G) m).Adj :=
  fun x y ↦ decidable_of_iff' _ (periodicStripGraph_adj_iff_three hexStep_abs_le_one x y)

private lemma coe_intModFin_sub_ediv {m : ℕ} (hm : 0 < m) (z : ℤ) :
    (((intModFin hm z).val : ℕ) : ℤ) = z - z / (m : ℤ) * (m : ℤ) := by
  rw [coe_intModFin]; linarith [Int.emod_add_mul_ediv z (m : ℤ), mul_comm (m : ℤ) (z / (m : ℤ))]

private lemma intModFin_add_sub_self {m : ℕ} (hm : 0 < m) (k : Fin m) (s : ℤ) :
    intModFin hm (((intModFin hm ((k.val : ℤ) + s)).val : ℤ) - s) = k := by
  ext
  have h1 := coe_intModFin hm (((intModFin hm ((k.val : ℤ) + s)).val : ℤ) - s)
  have h2 := coe_intModFin hm (k.val : ℤ)
  have hmod : (((intModFin hm ((k.val : ℤ) + s)).val : ℤ) - s) % (m : ℤ) =
      (k.val : ℤ) % (m : ℤ) := by
    rw [coe_intModFin, Int.sub_emod, Int.emod_emod, ← Int.sub_emod, add_sub_cancel_right]
  rw [hmod, ← h2] at h1
  exact Int.ofNat.inj (h1.trans (congrArg Nat.cast (congrArg Fin.val (intModFin_coe hm k))))

private lemma intModFin_succ_eq {m : ℕ} (hm : 0 < m) (k : Fin m) :
    intModFin hm ((k.val : ℤ) + 1) = ⟨(k.val + 1) % m, Nat.mod_lt _ hm⟩ := by
  ext; have h := coe_intModFin hm ((k.val : ℤ) + 1)
  have hcast : ((k.val : ℤ) + 1) % (m : ℤ) = (((k.val + 1) % m : ℕ) : ℤ) := by
    rw [show ((k.val : ℤ) + 1) = ((k.val + 1 : ℕ) : ℤ) by push_cast; rfl, Int.natCast_emod]
  rw [hcast] at h; exact Int.ofNat.inj h

private lemma rotSymmVertEquiv_eq_stripEmbed {n m : ℕ} (hn : 5 ≤ n) (hm : 2 ≤ m)
    (k : Fin m) (i : Fin n) :
    rotSymmVertEquiv hn hm (rotSymmMk (k, i)) =
      (intModFin (by omega) ((k.val : ℤ) + (stripEmbed hn i).1), (stripEmbed hn i).2) := by
  rw [rotSymmVertEquiv_mk]; dsimp [stripEmbed]
  split_ifs <;> simp [intModFin_coe, intModFin_succ_eq]

private def isoPeriodicStripOfEmbed {n : ℕ} (hn : 5 ≤ n) (G : SimpleGraph (Fin n)) {m : ℕ}
    (hm : 2 ≤ m) (step : Fin (n - 2) → Fin (n - 2) → ℤ → Prop)
    (hstep_iff : ∀ a b δ, step a b δ ↔
      ∃ i j : Fin n, G.Adj i j ∧ (stripEmbed hn i).2 = a ∧ (stripEmbed hn j).2 = b ∧
        (stripEmbed hn j).1 - (stripEmbed hn i).1 = δ) :
    rotSymmGraph G m ≃g periodicStripGraph step m where
  toEquiv := rotSymmVertEquiv hn hm
  map_rel_iff' := fun {u v} ↦ by
    have hm0 : 0 < m := by omega
    let e := rotSymmVertEquiv hn hm; have he := rotSymmVertEquiv_eq_stripEmbed hn hm
    rw [periodicStripGraph_adj, rotSymmGraph_adj, e.injective.ne_iff]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · have lift_dir : ∀ x y : Fin m × Fin (n - 2), ∀ q : ℤ,
          step x.2 y.2 ((y.1 : ℤ) - (x.1 : ℤ) + q * (m : ℤ)) →
          ∃ p p' : Fin m × Fin n, e (rotSymmMk p) = x ∧ e (rotSymmMk p') = y ∧
            p.1 = p'.1 ∧ G.Adj p.2 p'.2 := by
        intro x y q hs
        obtain ⟨i, j, hadj, hi, hj, hδ⟩ := (hstep_iff _ _ _).mp hs
        let k : Fin m := intModFin hm0 ((x.1 : ℤ) - (stripEmbed hn i).1)
        refine ⟨(k, i), (k, j), ?_, ?_, rfl, hadj⟩
        · rw [he k i]; refine Prod.ext ?_ hi
          simpa [k, sub_eq_add_neg] using intModFin_add_sub_self hm0 x.1 (-(stripEmbed hn i).1)
        · rw [he k j]; refine Prod.ext ?_ hj
          have hk' : intModFin hm0 ((k.val : ℤ) + (stripEmbed hn j).1) =
              intModFin hm0 ((x.1 : ℤ) - (stripEmbed hn i).1 + (stripEmbed hn j).1) := by
            ext
            have hm_eq : ((k.val : ℤ) + (stripEmbed hn j).1) % (m : ℤ) =
                ((x.1 : ℤ) - (stripEmbed hn i).1 + (stripEmbed hn j).1) % (m : ℤ) := by
              rw [coe_intModFin hm0, Int.add_emod, Int.emod_emod, ← Int.add_emod]
            exact Int.ofNat.inj
              ((coe_intModFin hm0 _).trans (hm_eq.trans (coe_intModFin hm0 _).symm))
          have heq_z : (x.1 : ℤ) - (stripEmbed hn i).1 + (stripEmbed hn j).1 =
              (y.1 : ℤ) + q * (m : ℤ) := by linarith
          rw [hk', heq_z, intModFin_add_mul, intModFin_coe]
      rintro ⟨q, h | h⟩
      · obtain ⟨p, p', hp, hp', h1, hadj⟩ := lift_dir (e u) (e v) q h
        exact ⟨p, p', e.injective hp, e.injective hp', h1, hadj⟩
      · obtain ⟨p, p', hp, hp', h1, hadj⟩ := lift_dir (e v) (e u) q h
        exact ⟨p', p, e.injective hp', e.injective hp, h1.symm, hadj.symm⟩
    · rintro ⟨⟨k, i⟩, ⟨k', j⟩, rfl, rfl, hkk', hadj⟩
      dsimp at hkk'; subst hkk'
      change ∃ q : ℤ, step (e (rotSymmMk (k, i))).2 (e (rotSymmMk (k, j))).2 _ ∨ _
      rw [he k i, he k j]
      have hi := coe_intModFin_sub_ediv hm0 ((k.val : ℤ) + (stripEmbed hn i).1)
      have hj := coe_intModFin_sub_ediv hm0 ((k.val : ℤ) + (stripEmbed hn j).1)
      refine ⟨((k.val : ℤ) + (stripEmbed hn j).1) / (m : ℤ) -
          ((k.val : ℤ) + (stripEmbed hn i).1) / (m : ℤ),
        Or.inl ((hstep_iff _ _ _).mpr ⟨i, j, hadj, rfl, rfl, ?_⟩)⟩
      dsimp; rw [hi, hj]; ring

/-- Graph isomorphism $\mathcal{G}^m(G) \simeq \mathrm{periodicStripGraph}(\mathrm{pentStep}\ G, m)$
for any $5$-vertex graph `G` and `2 ≤ m`. -/
def rotSymmFiveIsoStrip (G : SimpleGraph (Fin 5)) {m : ℕ} (hm : 2 ≤ m) :
    rotSymmGraph G m ≃g periodicStripGraph (pentStep G) m :=
  isoPeriodicStripOfEmbed (by decide) G hm (pentStep G) fun _ _ _ ↦ by
    simp only [pentStep_iff, pentEmbed_eq_stripEmbed]

@[simp]
lemma rotSymmFiveIsoStrip_mk (G : SimpleGraph (Fin 5)) {m : ℕ} (hm : 2 ≤ m)
    (p : Fin m × Fin 5) :
    rotSymmFiveIsoStrip G hm (rotSymmMk p) =
      rotSymmVertEquiv (by decide) hm (rotSymmMk p) := by rfl

/-- Graph isomorphism $\mathcal{G}^m(G) \simeq \mathrm{periodicStripGraph}(\mathrm{hexStep}\ G, m)$
for any $6$-vertex graph `G` and `2 ≤ m`. -/
def rotSymmSixIsoStrip (G : SimpleGraph (Fin 6)) {m : ℕ} (hm : 2 ≤ m) :
    rotSymmGraph G m ≃g periodicStripGraph (hexStep G) m :=
  isoPeriodicStripOfEmbed (by decide) G hm (hexStep G) fun _ _ _ ↦ by
    simp only [hexStep_iff, hexEmbed_eq_stripEmbed]

@[simp]
lemma rotSymmSixIsoStrip_mk (G : SimpleGraph (Fin 6)) {m : ℕ} (hm : 2 ≤ m)
    (p : Fin m × Fin 6) :
    rotSymmSixIsoStrip G hm (rotSymmMk p) =
      rotSymmVertEquiv (by decide) hm (rotSymmMk p) := by rfl

end StripRepresentations

end Papers.arxiv_2105_07808
