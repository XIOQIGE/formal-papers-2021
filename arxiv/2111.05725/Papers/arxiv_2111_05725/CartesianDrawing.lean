module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Baptist Gauci and Jean Paul Zerafa,
   "On two graph isomorphism problems", arXiv:2111.05725 (arXiv:2111.05725v1),
   https://arxiv.org/abs/2111.05725. Original paper copyright (c) 2021 John Baptist Gauci and
   Jean Paul Zerafa, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2111_05725.Defs
public import Papers.arxiv_2111_05725.FourCyclesBase
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Cartesian Product Drawings of Accordion Graphs and Bogdanowicz's Theorem

Cartesian product realizations of accordion graphs $A[n, k]$ on $C_{2n/\gcd(n,k)} \square
P_{\gcd(n,k)}$ via edge deletions and twisted chord additions, together with Bogdanowicz's
criterion for $\mathrm{Ci}[n', \{a_1, a_2\}] \simeq C_{n_1} \square C_{n_2}$, following Section 1
of Gauci and Zerafa (`arXiv:2111.05725v1`).

## Main declarations

- `two_mul_div_gcd_mul_gcd`, `cartesianAccordionEquiv`, `accordionCutEdges`, `boxProdTwistedGraph`,
  `boxProdIsoAccordionDeleteCutEdges`, `accordionDeleteCutEdges_iso_boxProd`,
  `boxProdTwistedGraphIsoAccordion`, `cycleAddChordsGraph`, `cycleAddChordsGraphIsoAccordion`,
  `boxProdTwistedGraph_four_five_iso_accordion_ten_five`,
  `quarticCirculant_iso_boxProd_cycleGraph_iff`.

## Source correspondence

- ``: `boxProdTwistedGraph_four_five_iso_accordion_ten_five`.
- ``: `two_mul_div_gcd_mul_gcd`, `cartesianAccordionEquiv`,
  `accordionCutEdges`, `boxProdIsoAccordionDeleteCutEdges`, `accordionDeleteCutEdges_iso_boxProd`,
  `boxProdTwistedGraph`, `boxProdTwistedGraphIsoAccordion`, `cycleAddChordsGraph`,
  `cycleAddChordsGraphIsoAccordion`.
- Section 1 (`\cite{bogdanowicz}`, lines 86–93): `quarticCirculant_iso_boxProd_cycleGraph_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_05725

open SimpleGraph

/-! ### Cartesian-to-Accordion coordinates and cut-edge deletion -/

/-- For all natural numbers `n` and `k`, `(2 * n / Nat.gcd n k) * Nat.gcd n k = 2 * n`. -/
theorem two_mul_div_gcd_mul_gcd (n k : ℕ) : (2 * n / Nat.gcd n k) * Nat.gcd n k = 2 * n :=
  Nat.div_mul_cancel (dvd_mul_of_dvd_right (Nat.gcd_dvd_left n k) 2)

private lemma two_mul_div_gcd_eq (n k : ℕ) : 2 * n / Nat.gcd n k = 2 * (n / Nat.gcd n k) := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hq_pos : 0 < Nat.gcd n k := Nat.gcd_pos_of_pos_left k (by omega)
    have hn_eq := (Nat.div_mul_cancel (Nat.gcd_dvd_left n k)).symm
    calc 2 * n / Nat.gcd n k = (2 * (n / Nat.gcd n k) * Nat.gcd n k) / Nat.gcd n k := by
          rw [mul_assoc, ← hn_eq]
      _ = 2 * (n / Nat.gcd n k) := Nat.mul_div_cancel _ hq_pos
private lemma four_le_two_mul_div_gcd {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2) :
    4 ≤ 2 * n / Nat.gcd n k :=
  (Nat.le_div_iff_mul_le (Nat.gcd_pos_of_pos_right n (by omega))).mpr
    (by have := Nat.gcd_le_right n (by omega : 0 < k); omega)
private lemma idx_mod_gcd_eq {n k : ℕ} (j : Fin (Nat.gcd n k)) (m : ℕ) :
    ((j.val + m * k) % n) % Nat.gcd n k = j.val := by
  let g := Nat.gcd n k
  have hdiv (jv : ℕ) : (jv + m * k) % g = jv % g := by
    obtain ⟨k', hk'⟩ : ∃ k', k = g * k' := Nat.gcd_dvd_right n k
    rw [hk', show jv + m * (g * k') = jv + g * (m * k') by ring, Nat.add_mul_mod_self_left]
  rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left n k), hdiv j.val, Nat.mod_eq_of_lt j.isLt]
private def paritySum {n : ℕ} (par : ℕ) (a : Fin n) : Fin n ⊕ Fin n :=
  if par % 2 = 0 then Sum.inr a else Sum.inl a
private lemma paritySum_inj {n : ℕ} {p₁ p₂ : ℕ} {a b : Fin n}
    (h : paritySum p₁ a = paritySum p₂ b) : (p₁ % 2 = 0 ↔ p₂ % 2 = 0) ∧ a = b := by
  dsimp only [paritySum] at h
  by_cases hp₁ : p₁ % 2 = 0 <;> by_cases hp₂ : p₂ % 2 = 0 <;>
    simp only [hp₁, hp₂, ↓reduceIte, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq] at h ⊢ <;>
    exact ⟨trivial, h⟩

/-- Canonical bijection between `Fin (2 * n / Nat.gcd n k) × Fin (Nat.gcd n k)` and `Fin n ⊕ Fin n`,
sending `(s, j)` to `.inr ⟨(j + (s / 2) * k) % n, _⟩` for even `s` and `.inl` for odd `s`. -/
noncomputable def cartesianAccordionEquiv {n k : ℕ} (hn : 1 ≤ n) :
    Fin (2 * n / Nat.gcd n k) × Fin (Nat.gcd n k) ≃ Fin n ⊕ Fin n :=
  Equiv.ofBijective
    (fun p ↦ if p.1.val % 2 = 0 then Sum.inr ⟨(p.2.val + (p.1.val / 2) * k) % n, Nat.mod_lt _ hn⟩
      else Sum.inl ⟨(p.2.val + (p.1.val / 2) * k) % n, Nat.mod_lt _ hn⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun ⟨s₁, j₁⟩ ⟨s₂, j₂⟩ h ↦ by
      obtain ⟨hpar, hfin⟩ := paritySum_inj h
      have hidx := congrArg Fin.val hfin; dsimp only at hpar hidx
      have hj_eq : j₁.val = j₂.val := by
        rw [← idx_mod_gcd_eq j₁ (s₁.val / 2), hidx, idx_mod_gcd_eq j₂ (s₂.val / 2)]
      let q := Nat.gcd n k; let m₀ := n / q; let k' := k / q
      have hq_pos : 0 < q := Nat.gcd_pos_of_pos_left k hn
      have hmod_n : Nat.ModEq (q * m₀) (j₂.val + q * (s₁.val / 2 * k'))
          (j₂.val + q * (s₂.val / 2 * k')) := by
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)]
        have hk_eq (m : ℕ) : q * (m * k') = m * k := by
          calc q * (m * k') = m * (q * k') := by ring
            _ = m * k := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)]
        rw [hk_eq, hk_eq]; rw [hj_eq] at hidx; exact hidx
      have hmod_m₀ : Nat.ModEq m₀ (s₁.val / 2) (s₂.val / 2) :=
        Nat.ModEq.cancel_right_of_coprime (Nat.coprime_div_gcd_div_gcd hq_pos)
          (Nat.ModEq.mul_left_cancel' (by omega) (Nat.ModEq.add_left_cancel' j₂.val hmod_n))
      have hs₁_lt : s₁.val < 2 * m₀ := Nat.lt_of_lt_of_eq s₁.isLt (two_mul_div_gcd_eq n k)
      have hs₂_lt : s₂.val < 2 * m₀ := Nat.lt_of_lt_of_eq s₂.isLt (two_mul_div_gcd_eq n k)
      have hdiv_eq : s₁.val / 2 = s₂.val / 2 := by
        rwa [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod_m₀
      ext <;> [(dsimp only; omega); exact hj_eq],
      by simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
         rw [two_mul_div_gcd_mul_gcd, two_mul]⟩)

/-- Explicit characterization of `cartesianAccordionEquiv` on pairs. -/
theorem cartesianAccordionEquiv_def {n k : ℕ} (hn : 1 ≤ n)
    (p : Fin (2 * n / Nat.gcd n k) × Fin (Nat.gcd n k)) : cartesianAccordionEquiv (k := k) hn p =
      if p.1.val % 2 = 0 then Sum.inr ⟨(p.2.val + (p.1.val / 2) * k) % n, Nat.mod_lt _ hn⟩
      else Sum.inl ⟨(p.2.val + (p.1.val / 2) * k) % n, Nat.mod_lt _ hn⟩ := by rfl

@[simp, grind =]
theorem cartesianAccordionEquiv_apply {n k : ℕ} (hn : 1 ≤ n)
    (p : Fin (2 * n / Nat.gcd n k) × Fin (Nat.gcd n k)) : cartesianAccordionEquiv (k := k) hn p =
      if p.1.val % 2 = 0 then Sum.inr ⟨(p.2.val + (p.1.val / 2) * k) % n, Nat.mod_lt _ hn⟩
      else Sum.inl ⟨(p.2.val + (p.1.val / 2) * k) % n, Nat.mod_lt _ hn⟩ := by rfl

/-- Periodic outer/inner cut edges of `accordionGraph n k` where `(a + 1) % gcd n k = 0`. -/
def accordionCutEdges (n k : ℕ) : Set (Sym2 (Fin n ⊕ Fin n)) :=
  {e | ∃ a b : Fin n, (a.val + 1) % Nat.gcd n k = 0 ∧ b.val = (a.val + 1) % n ∧
    (e = s(.inl a, .inl b) ∨ e = s(.inr a, .inr b))}

/-- Explicit unfolding equation for `accordionCutEdges`. -/
theorem accordionCutEdges_def (n k : ℕ) :
    accordionCutEdges n k = {e | ∃ a b : Fin n, (a.val + 1) % Nat.gcd n k = 0 ∧
      b.val = (a.val + 1) % n ∧ (e = s(.inl a, .inl b) ∨ e = s(.inr a, .inr b))} := by rfl

@[simp, grind =]
theorem mem_accordionCutEdges {n k : ℕ} {e : Sym2 (Fin n ⊕ Fin n)} :
    e ∈ accordionCutEdges n k ↔ ∃ a b : Fin n, (a.val + 1) % Nat.gcd n k = 0 ∧
      b.val = (a.val + 1) % n ∧ (e = s(.inl a, .inl b) ∨ e = s(.inr a, .inr b)) := Iff.rfl

/-- Membership in `accordionCutEdges n k` is decidable for all `n k : ℕ`. -/
instance instDecidablePredMemAccordionCutEdges (n k : ℕ) :
    DecidablePred (· ∈ accordionCutEdges n k) := fun _ ↦ decidable_of_iff' _ mem_accordionCutEdges

private lemma paritySum_adj_same {n k : ℕ} (par : ℕ) (a b : Fin n) :
    (accordionGraph n k).Adj (paritySum par a) (paritySum par b) ↔
      (SimpleGraph.cycleGraph n).Adj a b := by dsimp only [paritySum]; split_ifs <;> simp
private lemma spoke_inl_inr_notMem_accordionCutEdges {n k : ℕ} (a b : Fin n) :
    s(Sum.inl a, Sum.inr b) ∉ accordionCutEdges n k := by rintro ⟨_, _, _, _, h | h⟩ <;> simp at h
private lemma fin_add_one_val {n : ℕ} [NeZero n] (a : Fin n) : (a + 1).val = (a.val + 1) % n := by
  rcases n with _ | m
  · exact absurd rfl (NeZero.ne 0)
  · rw [Fin.val_add]
    change (a.val + 1 % (m + 1)) % (m + 1) = (a.val + 1) % (m + 1); rw [Nat.add_mod_mod]
private lemma fin_sub_one_val {n : ℕ} [NeZero n] (hn : 2 ≤ n) {a : Fin n} (ha : 1 ≤ a.val) :
    (a - 1).val = a.val - 1 := by
  rcases n with _ | _ | m <;> [omega; omega; exact Fin.sub_val_of_le (Fin.le_def.mpr ha)]
private lemma fin_add_one_ne_self {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : Fin n) : a + 1 ≠ a := by
  intro h; have hv := (fin_add_one_val a).symm.trans (congrArg Fin.val h); have := a.isLt
  by_cases hlt : a.val + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · rw [show a.val + 1 = n by omega, Nat.mod_self] at hv; omega
private lemma fin_add_two_ne_self {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a : Fin n) : a + 1 + 1 ≠ a := by
  intro h; have h1 := congrArg Fin.val h
  rw [fin_add_one_val, fin_add_one_val, Nat.mod_add_mod] at h1; have := a.isLt
  by_cases hlt : a.val + 2 < n
  · rw [Nat.mod_eq_of_lt hlt] at h1; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
private lemma paritySum_step_mem_accordionCutEdges_iff {n k : ℕ} [NeZero n] (hn : 3 ≤ n)
    (par : ℕ) (a : Fin n) : s(paritySum par a, paritySum par (a + 1)) ∈ accordionCutEdges n k ↔
      (a.val + 1) % Nat.gcd n k = 0 := by
  rw [mem_accordionCutEdges]
  refine ⟨fun ⟨x, y, hmod, hy, h⟩ ↦ ?_, fun hmod ↦ ⟨a, a + 1, hmod, fin_add_one_val a, ?_⟩⟩
  · have hy_eq : y = x + 1 := Fin.ext (hy.trans (fin_add_one_val x).symm)
    subst hy_eq; dsimp only [paritySum] at h
    split_ifs at h <;> rcases h with h | h
    · simp at h
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Sum.inr.inj h1 ▸ hmod
      · exact (fin_add_two_ne_self hn a (by rw [Sum.inr.inj h2]; exact (Sum.inr.inj h1).symm)).elim
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Sum.inl.inj h1 ▸ hmod
      · exact (fin_add_two_ne_self hn a (by rw [Sum.inl.inj h2]; exact (Sum.inl.inj h1).symm)).elim
    · simp at h
  · dsimp only [paritySum]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
private lemma add_mod_div_gcd_mul_mod (n k a b : ℕ) :
    (a + (b % (n / Nat.gcd n k)) * k) % n = (a + b * k) % n := by
  let q := Nat.gcd n k
  have hdvd : n ∣ (n / q) * k := ⟨k / q, by
    calc (n / q) * k = (n / q) * (q * (k / q)) := by
            rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)]
      _ = (n / q * q) * (k / q) := by ring
      _ = n * (k / q) := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left n k)]⟩
  exact (((Nat.mod_modEq b (n / q)).mul_right' k).of_dvd hdvd).add_left a
private lemma add_two_mul_mod_two {M : ℕ} (x y : ℕ) : ((x + 2 * y) % (2 * M)) % 2 = x % 2 := by
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 M), Nat.add_mul_mod_self_left]
private lemma add_two_mul_mod_div_two {M : ℕ} (hM : 0 < M) (x y : ℕ) :
    ((x + 2 * y) % (2 * M)) / 2 = (x / 2 + y) % M := by
  let R := (x / 2 + y) % M; let Q := (x / 2 + y) / M
  have hR : R < M := Nat.mod_lt _ hM
  have h1 : M * Q + R = x / 2 + y := Nat.div_add_mod (x / 2 + y) M
  have hid : x + 2 * y = (2 * R + x % 2) + (2 * M) * Q := by
    calc x + 2 * y = 2 * (x / 2 + y) + x % 2 := by omega
      _ = 2 * (M * Q + R) + x % 2 := by rw [← h1]
      _ = (2 * R + x % 2) + (2 * M) * Q := by ring
  rw [hid, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega

/-! ### Twisted chord additions on `C_{n₁} □ P_{n₂}` and `C_{2n}` -/

/-- `cycleGraph n₁ □ pathGraph n₂` with twisted chords `(i, n₂ - 1) ~ ((i + 2 * γ) % n₁, 0)`
(``). -/
def boxProdTwistedGraph (n₁ n₂ γ : ℕ) : SimpleGraph (Fin n₁ × Fin n₂) :=
  (SimpleGraph.cycleGraph n₁ □ SimpleGraph.pathGraph n₂) ⊔
    SimpleGraph.fromRel (fun p q : Fin n₁ × Fin n₂ ↦
      p.2.val + 1 = n₂ ∧ q.2.val = 0 ∧ q.1.val = (p.1.val + 2 * γ) % n₁)

/-- Explicit unfolding equation for `boxProdTwistedGraph`. -/
theorem boxProdTwistedGraph_def (n₁ n₂ γ : ℕ) :
    boxProdTwistedGraph n₁ n₂ γ = (SimpleGraph.cycleGraph n₁ □ SimpleGraph.pathGraph n₂) ⊔
      SimpleGraph.fromRel (fun p q : Fin n₁ × Fin n₂ ↦
        p.2.val + 1 = n₂ ∧ q.2.val = 0 ∧ q.1.val = (p.1.val + 2 * γ) % n₁) := by rfl

@[simp, grind =]
theorem boxProdTwistedGraph_adj {n₁ n₂ γ : ℕ} {p q : Fin n₁ × Fin n₂} :
    (boxProdTwistedGraph n₁ n₂ γ).Adj p q ↔
      ((SimpleGraph.cycleGraph n₁).Adj p.1 q.1 ∧ p.2 = q.2 ∨
        (SimpleGraph.pathGraph n₂).Adj p.2 q.2 ∧ p.1 = q.1) ∨
        (p ≠ q ∧ ((p.2.val + 1 = n₂ ∧ q.2.val = 0 ∧ q.1.val = (p.1.val + 2 * γ) % n₁) ∨
          (q.2.val + 1 = n₂ ∧ p.2.val = 0 ∧ p.1.val = (q.1.val + 2 * γ) % n₁))) := by
  simp [boxProdTwistedGraph]

/-- Adjacency in `boxProdTwistedGraph n₁ n₂ γ` is decidable for all `n₁ n₂ γ : ℕ`. -/
instance instDecidableRelBoxProdTwistedGraphAdj (n₁ n₂ γ : ℕ) :
    DecidableRel (boxProdTwistedGraph n₁ n₂ γ).Adj :=
  fun _ _ ↦ decidable_of_iff' _ boxProdTwistedGraph_adj

private lemma cartesianAccordionEquiv_eval_even {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k ≤ n / 2) [NeZero (2 * n / Nat.gcd n k)]
    (s : Fin (2 * n / Nat.gcd n k)) (j : Fin (Nat.gcd n k)) (hs : s.val % 2 = 0) :
    cartesianAccordionEquiv (by omega) (s, j) =
        Sum.inr ⟨(j.val + s.val / 2 * k) % n, Nat.mod_lt _ (by omega)⟩ ∧
      cartesianAccordionEquiv (by omega) (s + 1, j) =
        Sum.inl ⟨(j.val + s.val / 2 * k) % n, Nat.mod_lt _ (by omega)⟩ := by
  have hm₀ : 2 ≤ n / Nat.gcd n k := by
    have := four_le_two_mul_div_gcd hk1 hk2; have := two_mul_div_gcd_eq n k; omega
  have hs_lt := Nat.lt_of_lt_of_eq s.isLt (two_mul_div_gcd_eq n k)
  have hs1_eq : (s + 1).val = s.val + 1 := (fin_add_one_val s).trans
    ((congrArg ((s.val + 1) % ·) (two_mul_div_gcd_eq n k)).trans (Nat.mod_eq_of_lt (by omega)))
  rw [cartesianAccordionEquiv_apply, cartesianAccordionEquiv_apply]
  simp only [hs, ↓reduceIte, show (s + 1).val % 2 = 1 by omega, one_ne_zero,
    show (s + 1).val / 2 = s.val / 2 by omega, and_self]
private lemma cartesianAccordionEquiv_eval_odd {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k ≤ n / 2) [NeZero (2 * n / Nat.gcd n k)]
    (s : Fin (2 * n / Nat.gcd n k)) (j : Fin (Nat.gcd n k)) (hs : s.val % 2 = 1) :
    let a : Fin n := ⟨(j.val + s.val / 2 * k) % n, Nat.mod_lt _ (by omega)⟩
    cartesianAccordionEquiv (by omega) (s, j) = Sum.inl a ∧
      cartesianAccordionEquiv (by omega) (s + 1, j) =
        Sum.inr ⟨(a.val + k) % n, Nat.mod_lt _ (by omega)⟩ := by
  let m₀ := n / Nat.gcd n k
  have hm₀_pos : 0 < m₀ := by
    have := four_le_two_mul_div_gcd hk1 hk2; have := two_mul_div_gcd_eq n k; omega
  have hs1_val := (fin_add_one_val s).trans (congrArg ((s.val + 1) % ·) (two_mul_div_gcd_eq n k))
  have hx : s.val + 1 = 0 + 2 * (s.val / 2 + 1) := by omega
  have hs1_even : (s + 1).val % 2 = 0 := by rw [hs1_val, hx, add_two_mul_mod_two]
  have hs1_div : (s + 1).val / 2 = (s.val / 2 + 1) % m₀ := by
    rw [hs1_val, hx, add_two_mul_mod_div_two hm₀_pos, Nat.zero_div, zero_add]
  rw [cartesianAccordionEquiv_apply, cartesianAccordionEquiv_apply]
  simp only [hs, one_ne_zero, ↓reduceIte, hs1_even, hs1_div, true_and, Sum.inr.injEq, Fin.ext_iff]
  rw [add_mod_div_gcd_mul_mod, right_distrib, one_mul, ← add_assoc, Nat.mod_add_mod]
private lemma cartesianAccordionEquiv_eval_path {n k : ℕ} [NeZero n] (hn : 3 ≤ n)
    (s : Fin (2 * n / Nat.gcd n k)) {j₁ j₂ : Fin (Nat.gcd n k)} (hj : j₁.val + 1 = j₂.val) :
    let a : Fin n := ⟨(j₁.val + s.val / 2 * k) % n, Nat.mod_lt _ (by omega)⟩
    cartesianAccordionEquiv (by omega) (s, j₂) = paritySum s.val (a + 1) ∧
      (a.val + 1) % Nat.gcd n k ≠ 0 := by
  let a : Fin n := ⟨(j₁.val + s.val / 2 * k) % n, Nat.mod_lt _ (by omega)⟩
  have hb : (⟨(j₂.val + s.val / 2 * k) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = a + 1 := by
    apply Fin.ext; dsimp only; rw [fin_add_one_val a, ← hj]
    change (j₁.val + 1 + s.val / 2 * k) % n = ((j₁.val + s.val / 2 * k) % n + 1) % n
    rw [Nat.mod_add_mod, show j₁.val + 1 + s.val / 2 * k = j₁.val + s.val / 2 * k + 1 by ring]
  have := j₂.isLt
  exact ⟨congrArg (paritySum s.val) hb, by
    rw [← Nat.mod_add_mod, idx_mod_gcd_eq j₁ (s.val / 2), Nat.mod_eq_of_lt (by omega)]; omega⟩
private lemma cartesianAccordionEquiv_eval_twist {n k : ℕ} [NeZero n] (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k ≤ n / 2) (s₁ : Fin (2 * n / Nat.gcd n k)) (j₁ : Fin (Nat.gcd n k))
    (hj₁ : j₁.val + 1 = Nat.gcd n k) :
    let a : Fin n := ⟨(j₁.val + s₁.val / 2 * k) % n, Nat.mod_lt _ (by omega)⟩
    let p₂ : Fin (2 * n / Nat.gcd n k) × Fin (Nat.gcd n k) :=
      (⟨(s₁.val + 2 * leastCongrPos n k) % (2 * n / Nat.gcd n k),
          Nat.mod_lt _ (by have := four_le_two_mul_div_gcd hk1 hk2; omega)⟩,
        ⟨0, Nat.gcd_pos_of_pos_left k (by omega)⟩)
    cartesianAccordionEquiv (by omega) p₂ = paritySum s₁.val (a + 1) ∧
      (a.val + 1) % Nat.gcd n k = 0 ∧ (s₁, j₁) ≠ p₂ := by
  let q := Nat.gcd n k; let n₁ := 2 * n / q; let m₀ := n / q; let γ := leastCongrPos n k
  have hn₁_ge : 4 ≤ n₁ := four_le_two_mul_div_gcd hk1 hk2
  have hn₁_eq : n₁ = 2 * m₀ := two_mul_div_gcd_eq n k
  let a : Fin n := ⟨(j₁.val + s₁.val / 2 * k) % n, Nat.mod_lt _ (by omega)⟩
  let p₂ : Fin n₁ × Fin q := (⟨(s₁.val + 2 * γ) % n₁, Nat.mod_lt _ (by omega)⟩,
    ⟨0, Nat.gcd_pos_of_pos_left k (by omega)⟩)
  have hmod_eq := congrArg ((s₁.val + 2 * γ) % ·) hn₁_eq
  have hs₂_par : p₂.1.val % 2 = s₁.val % 2 := by dsimp only [p₂]; rw [hmod_eq, add_two_mul_mod_two]
  have hs₂_div : p₂.1.val / 2 = (s₁.val / 2 + γ) % m₀ := by
    dsimp only [p₂]; rw [hmod_eq, add_two_mul_mod_div_two (by omega)]
  have hb_eq : (⟨(0 + p₂.1.val / 2 * k) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = a + 1 := by
    apply Fin.ext; dsimp only
    rw [fin_add_one_val a, hs₂_div, add_mod_div_gcd_mul_mod, zero_add, right_distrib,
      (leastCongrPos_modEq (n := n) (k := k) (by omega)).add_left (s₁.val / 2 * k)]
    change (s₁.val / 2 * k + q) % n = ((j₁.val + s₁.val / 2 * k) % n + 1) % n
    rw [Nat.mod_add_mod, show j₁.val + s₁.val / 2 * k + 1 = s₁.val / 2 * k + (j₁.val + 1) by ring,
      hj₁]
  have hp₂_eval : cartesianAccordionEquiv (k := k) (by omega) p₂ = paritySum s₁.val (a + 1) := by
    rw [show cartesianAccordionEquiv (k := k) (by omega) p₂ = paritySum p₂.1.val _ from rfl, hb_eq]
    dsimp only [paritySum]; rw [hs₂_par]
  exact ⟨hp₂_eval, by rw [← Nat.mod_add_mod, idx_mod_gcd_eq j₁ _, hj₁, Nat.mod_self], fun heq ↦
    fin_add_one_ne_self (by omega) a (paritySum_inj (hp₂_eval.symm.trans
      (congrArg (cartesianAccordionEquiv (k := k) (by omega)) heq.symm))).2⟩
private lemma boxProd_and_twisted_adj_iff {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2)
    (p₁ p₂ : Fin (2 * n / Nat.gcd n k) × Fin (Nat.gcd n k)) :
    ((SimpleGraph.cycleGraph (2 * n / Nat.gcd n k) □
          SimpleGraph.pathGraph (Nat.gcd n k)).Adj p₁ p₂ ↔
        ((accordionGraph n k).deleteEdges (accordionCutEdges n k)).Adj
          (cartesianAccordionEquiv (by omega) p₁) (cartesianAccordionEquiv (by omega) p₂)) ∧
      ((boxProdTwistedGraph (2 * n / Nat.gcd n k) (Nat.gcd n k) (leastCongrPos n k)).Adj p₁ p₂ ↔
        (accordionGraph n k).Adj
          (cartesianAccordionEquiv (by omega) p₁) (cartesianAccordionEquiv (by omega) p₂)) := by
  let q := Nat.gcd n k; let n₁ := 2 * n / q; let γ := leastCongrPos n k
  have hn₁ : 4 ≤ n₁ := four_le_two_mul_div_gcd hk1 hk2
  have : NeZero n₁ := ⟨by omega⟩; have : NeZero n := ⟨by omega⟩
  let e := cartesianAccordionEquiv (n := n) (k := k) (by omega)
  let G₀ := SimpleGraph.cycleGraph n₁ □ SimpleGraph.pathGraph q
  let T := SimpleGraph.fromRel (fun p r : Fin n₁ × Fin q ↦
    p.2.val + 1 = q ∧ r.2.val = 0 ∧ r.1.val = (p.1.val + 2 * γ) % n₁)
  have hG₀_fwd : ∀ x y : Fin n₁ × Fin q, G₀.Adj x y →
      (accordionGraph n k).Adj (e x) (e y) ∧ s(e x, e y) ∉ accordionCutEdges n k := by
    have hfst (s : Fin n₁) (j : Fin q) : (accordionGraph n k).Adj (e (s, j)) (e (s + 1, j)) ∧
        s(e (s, j), e (s + 1, j)) ∉ accordionCutEdges n k := by
      by_cases hs : s.val % 2 = 0
      · obtain ⟨h1, h2⟩ := cartesianAccordionEquiv_eval_even hn hk1 hk2 s j hs
        rw [h1, h2, Sym2.eq_swap]; exact ⟨accordionGraph_adj_inr_inl _ _ |>.mpr (Or.inl rfl),
          spoke_inl_inr_notMem_accordionCutEdges _ _⟩
      · obtain ⟨h1, h2⟩ := cartesianAccordionEquiv_eval_odd hn hk1 hk2 s j (by omega)
        rw [h1, h2]; exact ⟨accordionGraph_adj_inl_inr _ _ |>.mpr (Or.inr rfl),
          spoke_inl_inr_notMem_accordionCutEdges _ _⟩
    have hsnd (s : Fin n₁) {j₁ j₂ : Fin q} (hj : j₁.val + 1 = j₂.val) :
        (accordionGraph n k).Adj (e (s, j₁)) (e (s, j₂)) ∧
          s(e (s, j₁), e (s, j₂)) ∉ accordionCutEdges n k := by
      obtain ⟨h2, hnot⟩ := cartesianAccordionEquiv_eval_path hn s hj
      rw [show e (s, j₁) = paritySum s.val ⟨(j₁.val + s.val / 2 * k) % n, _⟩ from rfl, h2,
        paritySum_adj_same]
      exact ⟨TauCeti.cycleGraph_adj_add_one hn _,
        fun hm ↦ hnot ((paritySum_step_mem_accordionCutEdges_iff hn s.val _).mp hm)⟩
    rintro ⟨s₁, j₁⟩ ⟨s₂, j₂⟩ hadj
    rcases SimpleGraph.boxProd_adj.mp hadj with ⟨hc, h2⟩ | ⟨hp, h1⟩
    · dsimp only at hc h2; subst h2
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hc with rfl | rfl
      · exact hfst s₁ j₁
      · obtain ⟨ha, hc'⟩ := hfst s₂ j₁; rw [Sym2.eq_swap] at hc'; exact ⟨ha.symm, hc'⟩
    · dsimp only at hp h1; subst h1
      rcases SimpleGraph.pathGraph_adj.mp hp with hj | hj
      · exact hsnd s₁ hj
      · obtain ⟨ha, hc'⟩ := hsnd s₁ hj; rw [Sym2.eq_swap] at hc'; exact ⟨ha.symm, hc'⟩
  have hT_fwd : ∀ x y : Fin n₁ × Fin q, T.Adj x y →
      (accordionGraph n k).Adj (e x) (e y) ∧ s(e x, e y) ∈ accordionCutEdges n k := by
    have hdir : ∀ x y : Fin n₁ × Fin q,
        x.2.val + 1 = q → y.2.val = 0 → y.1.val = (x.1.val + 2 * γ) % n₁ →
        (accordionGraph n k).Adj (e x) (e y) ∧ s(e x, e y) ∈ accordionCutEdges n k := by
      rintro ⟨s₁, j₁⟩ ⟨s₂, j₂⟩ hj₁ hj₂ hs₂; dsimp only at hj₁ hj₂ hs₂
      obtain ⟨hp₂_eval, ha_mod, _⟩ := cartesianAccordionEquiv_eval_twist hn hk1 hk2 s₁ j₁ hj₁
      have hy_eq : (s₂, j₂) = (⟨(s₁.val + 2 * γ) % n₁, Nat.mod_lt _ (by omega)⟩,
          ⟨0, Nat.gcd_pos_of_pos_left k (by omega)⟩) := by ext <;> [exact hs₂; exact hj₂]
      rw [hy_eq, show e (s₁, j₁) = paritySum s₁.val _ from rfl, hp₂_eval, paritySum_adj_same]
      exact ⟨TauCeti.cycleGraph_adj_add_one hn _,
        (paritySum_step_mem_accordionCutEdges_iff hn s₁.val _).mpr ha_mod⟩
    intro x y hadj; rcases (SimpleGraph.fromRel_adj _ x y).mp hadj with ⟨_, h | h⟩
    · exact hdir x y h.1 h.2.1 h.2.2
    · obtain ⟨ha, hc⟩ := hdir y x h.1 h.2.1 h.2.2; rw [Sym2.eq_swap] at hc; exact ⟨ha.symm, hc⟩
  have hAcc_bwd : ∀ x y : Fin n₁ × Fin q, (accordionGraph n k).Adj (e x) (e y) →
      G₀.Adj x y ∨ T.Adj x y := by
    have hcyc (s₁ : Fin n₁) (j₁ : Fin q) (y : Fin n₁ × Fin q)
        (hy : e y = paritySum s₁.val
          (⟨(j₁.val + s₁.val / 2 * k) % n, Nat.mod_lt _ (by omega)⟩ + 1)) :
        G₀.Adj (s₁, j₁) y ∨ T.Adj (s₁, j₁) y := by
      have hj_lt := j₁.isLt
      by_cases hj_top : j₁.val + 1 = q
      · obtain ⟨hp₂_eval, _, hne⟩ := cartesianAccordionEquiv_eval_twist hn hk1 hk2 s₁ j₁ hj_top
        rw [← e.injective (hp₂_eval.trans hy.symm)]
        exact Or.inr ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne, Or.inl ⟨hj_top, rfl, rfl⟩⟩)
      · let y' : Fin n₁ × Fin q := (s₁, ⟨j₁.val + 1, by omega⟩)
        obtain ⟨hp₂_eval, _⟩ := cartesianAccordionEquiv_eval_path hn s₁ (j₂ := y'.2) rfl
        rw [← e.injective (hp₂_eval.trans hy.symm)]
        exact Or.inl (SimpleGraph.boxProd_adj.mpr
          (Or.inr ⟨SimpleGraph.pathGraph_adj.mpr (Or.inl rfl), rfl⟩))
    have hsp : ∀ (x y : Fin n₁ × Fin q) (a b : Fin n), e x = .inl a → e y = .inr b →
        (b.val = a.val ∨ b.val = (a.val + k) % n) → G₀.Adj x y := fun ⟨s₁, j₁⟩ y a b hx hy hsp ↦ by
      have hs_odd : s₁.val % 2 = 1 := by
        by_contra h0
        obtain ⟨he1, _⟩ := cartesianAccordionEquiv_eval_even hn hk1 hk2 s₁ j₁ (by omega)
        nomatch he1.symm.trans hx
      rcases hsp with hvert | hdiag
      · let s' : Fin n₁ := s₁ - 1
        have hs'_val : s'.val = s₁.val - 1 := fin_sub_one_val (by omega) (by omega)
        obtain ⟨he1, he2⟩ := cartesianAccordionEquiv_eval_even hn hk1 hk2 s' j₁ (by omega)
        have hs'1 : s' + 1 = s₁ := sub_add_cancel s₁ 1; rw [hs'1] at he2
        have ha' := (Sum.inl.inj (he2.symm.trans hx)).trans (Fin.ext hvert.symm)
        rw [← e.injective (by rw [hy, he1, ha'] : e (s', j₁) = e y)]
        exact SimpleGraph.boxProd_adj.mpr
          (Or.inl ⟨hs'1 ▸ (TauCeti.cycleGraph_adj_add_one (by omega) s').symm, rfl⟩)
      · obtain ⟨he1, he2⟩ := cartesianAccordionEquiv_eval_odd hn hk1 hk2 s₁ j₁ hs_odd
        have hey : e (s₁ + 1, j₁) = e y := by
          rw [hy, he2, Sum.inl.inj (he1.symm.trans hx)]; exact congrArg Sum.inr (Fin.ext hdiag.symm)
        rw [← e.injective hey]
        exact SimpleGraph.boxProd_adj.mpr
          (Or.inl ⟨TauCeti.cycleGraph_adj_add_one (by omega) s₁, rfl⟩)
    have hcyc_both : ∀ (x y : Fin n₁ × Fin q) (par : ℕ) (a b : Fin n),
        e x = paritySum par a → e y = paritySum par b → (SimpleGraph.cycleGraph n).Adj a b →
        G₀.Adj x y ∨ T.Adj x y := fun ⟨s₁, j₁⟩ ⟨s₂, j₂⟩ par a b hx hy hadj ↦ by
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
      · obtain ⟨hpar, ha_eq⟩ := paritySum_inj hx; dsimp only at ha_eq
        exact hcyc s₁ j₁ (s₂, j₂) (by
          rw [hy, ← ha_eq]; dsimp only [paritySum]; rw [if_congr hpar.symm rfl rfl])
      · obtain ⟨hpar, hb_eq⟩ := paritySum_inj hy; dsimp only at hb_eq
        exact (hcyc s₂ j₂ (s₁, j₁) (by
          rw [hx, ← hb_eq]; dsimp only [paritySum]; rw [if_congr hpar.symm rfl rfl])).imp
          SimpleGraph.Adj.symm SimpleGraph.Adj.symm
    intro x y hadj; rcases hx : e x with a | a <;> rcases hy : e y with b | b
    · rw [hx, hy, accordionGraph_adj_inl_inl] at hadj; exact hcyc_both x y 1 a b hx hy hadj
    · rw [hx, hy, accordionGraph_adj_inl_inr] at hadj; exact Or.inl (hsp x y a b hx hy hadj)
    · rw [hx, hy, accordionGraph_adj_inr_inl] at hadj; exact Or.inl (hsp y x b a hy hx hadj).symm
    · rw [hx, hy, accordionGraph_adj_inr_inr] at hadj; exact hcyc_both x y 0 a b hx hy hadj
  rw [SimpleGraph.deleteEdges_adj, boxProdTwistedGraph_def, SimpleGraph.sup_adj]
  exact ⟨⟨hG₀_fwd p₁ p₂, fun ⟨ha, hnc⟩ ↦ (hAcc_bwd p₁ p₂ ha).resolve_right
      fun ht ↦ hnc (hT_fwd p₁ p₂ ht).2⟩,
    ⟨fun h ↦ h.elim (fun h0 ↦ (hG₀_fwd p₁ p₂ h0).1) (fun ht ↦ (hT_fwd p₁ p₂ ht).1),
      hAcc_bwd p₁ p₂⟩⟩

/-- Isomorphism from `cycleGraph □ pathGraph` to `accordionGraph` minus `accordionCutEdges`
(``). -/
noncomputable def boxProdIsoAccordionDeleteCutEdges {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k ≤ n / 2) : (SimpleGraph.cycleGraph (2 * n / Nat.gcd n k) □
      SimpleGraph.pathGraph (Nat.gcd n k)) ≃g
      (accordionGraph n k).deleteEdges (accordionCutEdges n k) :=
  ⟨cartesianAccordionEquiv (by omega), (boxProd_and_twisted_adj_iff hn hk1 hk2 _ _).1.symm⟩
/-- Explicit characterization of `boxProdIsoAccordionDeleteCutEdges`. -/
theorem boxProdIsoAccordionDeleteCutEdges_def {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k ≤ n / 2) : (boxProdIsoAccordionDeleteCutEdges hn hk1 hk2).toEquiv =
      cartesianAccordionEquiv (by omega) := by rfl
@[simp, grind =]
theorem boxProdIsoAccordionDeleteCutEdges_apply {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k ≤ n / 2) (p : Fin (2 * n / Nat.gcd n k) × Fin (Nat.gcd n k)) :
    boxProdIsoAccordionDeleteCutEdges hn hk1 hk2 p =
      if p.1.val % 2 = 0 then Sum.inr ⟨(p.2.val + (p.1.val / 2) * k) % n, Nat.mod_lt _ (by omega)⟩
      else Sum.inl ⟨(p.2.val + (p.1.val / 2) * k) % n, Nat.mod_lt _ (by omega)⟩ := by rfl

/-- Deleting `accordionCutEdges n k` from `accordionGraph n k` yields a graph isomorphic to
`cycleGraph (2 * n / gcd n k) □ pathGraph (gcd n k)` (``). -/
theorem accordionDeleteCutEdges_iso_boxProd {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k ≤ n / 2) : Nonempty ((accordionGraph n k).deleteEdges (accordionCutEdges n k) ≃g
      SimpleGraph.cycleGraph (2 * n / Nat.gcd n k) □ SimpleGraph.pathGraph (Nat.gcd n k)) :=
  ⟨(boxProdIsoAccordionDeleteCutEdges hn hk1 hk2).symm⟩

/-- Isomorphism from `boxProdTwistedGraph` to `accordionGraph n k` (``). -/
noncomputable def boxProdTwistedGraphIsoAccordion {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k ≤ n / 2) : boxProdTwistedGraph (2 * n / Nat.gcd n k) (Nat.gcd n k)
      (leastCongrPos n k) ≃g accordionGraph n k :=
  ⟨cartesianAccordionEquiv (by omega), (boxProd_and_twisted_adj_iff hn hk1 hk2 _ _).2.symm⟩
/-- Explicit characterization of `boxProdTwistedGraphIsoAccordion`. -/
theorem boxProdTwistedGraphIsoAccordion_def {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2) :
    (boxProdTwistedGraphIsoAccordion hn hk1 hk2).toEquiv =
      cartesianAccordionEquiv (by omega) := by rfl
@[simp, grind =]
theorem boxProdTwistedGraphIsoAccordion_apply {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k ≤ n / 2) (p : Fin (2 * n / Nat.gcd n k) × Fin (Nat.gcd n k)) :
    boxProdTwistedGraphIsoAccordion hn hk1 hk2 p =
      if p.1.val % 2 = 0 then Sum.inr ⟨(p.2.val + (p.1.val / 2) * k) % n, Nat.mod_lt _ (by omega)⟩
      else Sum.inl ⟨(p.2.val + (p.1.val / 2) * k) % n, Nat.mod_lt _ (by omega)⟩ := by rfl

/-- `cycleGraph n₁` augmented with chords `i ~ (i + 2 * γ) % n₁` (``). -/
def cycleAddChordsGraph (n₁ γ : ℕ) : SimpleGraph (Fin n₁) :=
  SimpleGraph.cycleGraph n₁ ⊔ SimpleGraph.fromRel (fun i j : Fin n₁ ↦ j.val = (i.val + 2 * γ) % n₁)
/-- Explicit unfolding equation for `cycleAddChordsGraph`. -/
theorem cycleAddChordsGraph_def (n₁ γ : ℕ) : cycleAddChordsGraph n₁ γ = SimpleGraph.cycleGraph n₁ ⊔
    SimpleGraph.fromRel (fun i j : Fin n₁ ↦ j.val = (i.val + 2 * γ) % n₁) := by rfl
@[simp, grind =]
theorem cycleAddChordsGraph_adj {n₁ γ : ℕ} {i j : Fin n₁} :
    (cycleAddChordsGraph n₁ γ).Adj i j ↔ (SimpleGraph.cycleGraph n₁).Adj i j ∨
      (i ≠ j ∧ (j.val = (i.val + 2 * γ) % n₁ ∨ i.val = (j.val + 2 * γ) % n₁)) := by
  simp [cycleAddChordsGraph]

/-- Adjacency in `cycleAddChordsGraph n₁ γ` is decidable for all `n₁ γ : ℕ`. -/
instance instDecidableRelCycleAddChordsGraphAdj (n₁ γ : ℕ) :
    DecidableRel (cycleAddChordsGraph n₁ γ).Adj :=
  fun _ _ ↦ decidable_of_iff' _ cycleAddChordsGraph_adj
private lemma cycleGraph_adj_cast {a b : ℕ} (h : a = b) (i j : Fin a) :
    (SimpleGraph.cycleGraph b).Adj (Fin.cast h i) (Fin.cast h j) ↔
      (SimpleGraph.cycleGraph a).Adj i j := by subst h; rfl

/-- When `Nat.Coprime n k`, `cycleAddChordsGraph (2 * n) (leastCongrPos n k)` is isomorphic to
`accordionGraph n k` (``, coprime specialization `n₂ = 1`). -/
noncomputable def cycleAddChordsGraphIsoAccordion {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k ≤ n / 2) (hcop : Nat.Coprime n k) :
    cycleAddChordsGraph (2 * n) (leastCongrPos n k) ≃g accordionGraph n k :=
  have hgcd : Nat.gcd n k = 1 := hcop.gcd_eq_one
  have hn₁ : 2 * n = 2 * n / Nat.gcd n k := by rw [hgcd, Nat.div_one]
  let φ₀ : cycleAddChordsGraph (2 * n) (leastCongrPos n k) ≃g
      boxProdTwistedGraph (2 * n / Nat.gcd n k) (Nat.gcd n k) (leastCongrPos n k) :=
    ⟨⟨fun i ↦ (Fin.cast hn₁ i, ⟨0, by omega⟩), fun p ↦ Fin.cast hn₁.symm p.1,
      fun i ↦ by simp, fun ⟨_, _⟩ ↦ by ext <;> [simp; (dsimp only; omega)]⟩, fun {i j} ↦ by
        dsimp only [Equiv.coe_fn_mk]; rw [boxProdTwistedGraph_adj, cycleAddChordsGraph_adj]
        have hp_irrefl : ¬ (SimpleGraph.pathGraph (Nat.gcd n k)).Adj
            ⟨0, by omega⟩ ⟨0, by omega⟩ := SimpleGraph.irrefl _
        have hne : ((Fin.cast hn₁ i, (⟨0, by omega⟩ : Fin (Nat.gcd n k))) ≠
            (Fin.cast hn₁ j, ⟨0, by omega⟩)) ↔ i ≠ j := by simp [Prod.ext_iff]
        rw [cycleGraph_adj_cast hn₁ i j, hne]
        simp only [hp_irrefl, false_and, or_false, and_true, Fin.val_cast, hgcd, Nat.div_one,
          zero_add, true_and]⟩
  φ₀.trans (boxProdTwistedGraphIsoAccordion hn hk1 hk2)

/-- Explicit evaluation of `cycleAddChordsGraphIsoAccordion` on `i : Fin (2 * n)`. -/
theorem cycleAddChordsGraphIsoAccordion_def {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k ≤ n / 2) (hcop : Nat.Coprime n k) (i : Fin (2 * n)) :
    cycleAddChordsGraphIsoAccordion hn hk1 hk2 hcop i =
      if i.val % 2 = 0 then Sum.inr ⟨((i.val / 2) * k) % n, Nat.mod_lt _ (by omega)⟩
      else Sum.inl ⟨((i.val / 2) * k) % n, Nat.mod_lt _ (by omega)⟩ := by
  unfold cycleAddChordsGraphIsoAccordion
  simp only [RelIso.trans_apply, RelIso.coe_fn_mk, Equiv.coe_fn_mk,
    boxProdTwistedGraphIsoAccordion_apply, Fin.val_cast, zero_add]

@[simp, grind =]
theorem cycleAddChordsGraphIsoAccordion_apply {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k ≤ n / 2) (hcop : Nat.Coprime n k) (i : Fin (2 * n)) :
    cycleAddChordsGraphIsoAccordion hn hk1 hk2 hcop i =
      if i.val % 2 = 0 then Sum.inr ⟨((i.val / 2) * k) % n, Nat.mod_lt _ (by omega)⟩
      else Sum.inl ⟨((i.val / 2) * k) % n, Nat.mod_lt _ (by omega)⟩ :=
  cycleAddChordsGraphIsoAccordion_def hn hk1 hk2 hcop i

/-- Concrete realization of $A[10, 5]$ from $C_4 \square P_5$ with $\gamma = 1$
(``). -/
theorem boxProdTwistedGraph_four_five_iso_accordion_ten_five :
    leastCongrPos 10 5 = 1 ∧ Nonempty (boxProdTwistedGraph 4 5 1 ≃g accordionGraph 10 5) := by
  have hγ : leastCongrPos 10 5 = 1 :=
    le_antisymm (leastCongrPos_le (by omega) le_rfl (by decide)) (leastCongrPos_pos (by omega))
  have e := boxProdTwistedGraphIsoAccordion (n := 10) (k := 5) (by omega) (by omega) (by omega)
  rw [hγ] at e; exact ⟨hγ, ⟨e⟩⟩

/-! ### Bogdanowicz's Theorem -/

private def zmodFinEquiv (n : ℕ) [NeZero n] : ZMod n ≃ Fin n :=
  ⟨fun x ↦ ⟨x.val, ZMod.val_lt x⟩, fun i ↦ (i.val : ZMod n),
    fun x ↦ ZMod.natCast_zmod_val x, fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.isLt)⟩
private lemma zmodFinEquiv_val {n : ℕ} [NeZero n] (x : ZMod n) :
    (zmodFinEquiv n x).val = x.val := rfl
private lemma zmodFinEquiv_eq_zero_iff {n : ℕ} [NeZero n] {x y : ZMod n} :
    zmodFinEquiv n x = zmodFinEquiv n y ↔ x - y = 0 := by rw [Equiv.apply_eq_iff_eq, sub_eq_zero]
private lemma cycleGraph_adj_zmodFinEquiv {n : ℕ} (hn : 3 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    ∀ x y : ZMod n, (SimpleGraph.cycleGraph n).Adj (zmodFinEquiv n x) (zmodFinEquiv n y) ↔
      x - y = 1 ∨ y - x = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩; intro _ x y
  have hsub (a b : Fin (m + 3)) : (((a - b).val : ℕ) : ZMod (m + 3)) =
      ((a.val : ℕ) : ZMod (m + 3)) - ((b.val : ℕ) : ZMod (m + 3)) := by
    by_cases hab : b.val ≤ a.val
    · rw [Fin.sub_val_of_le (Fin.le_def.mpr hab), Nat.cast_sub hab]
    · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega)),
        show m + 3 + a.val - b.val = m + 3 - b.val + a.val by omega,
        Nat.cast_add, Nat.cast_sub (le_of_lt b.isLt), ZMod.natCast_self, zero_sub]; abel
  have h1 (a b : ZMod (m + 3)) :
      zmodFinEquiv (m + 3) a - zmodFinEquiv (m + 3) b = 1 ↔ a - b = 1 := by
    rw [Fin.ext_iff, Fin.val_one, ← ZMod.val_eq_one (by omega : 1 < m + 3) (a - b)]
    have hl := hsub (zmodFinEquiv (m + 3) a) (zmodFinEquiv (m + 3) b)
    rw [zmodFinEquiv_val, zmodFinEquiv_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hl
    rw [← hl, ZMod.val_natCast_of_lt (zmodFinEquiv (m + 3) a - zmodFinEquiv (m + 3) b).isLt]
  rw [SimpleGraph.cycleGraph_adj, h1 x y, h1 y x]
private lemma coprime_right_of_gcd_mul_eq_left {n₁ n₂ a : ℕ} (hn₁ : 1 ≤ n₁)
    (hg : n₁ = Nat.gcd (n₁ * n₂) a) (hcop : Nat.Coprime n₁ n₂) : Nat.Coprime a n₂ := by
  let d := Nat.gcd a n₂
  have hd_n₂ : d ∣ n₂ := Nat.gcd_dvd_right a n₂
  have hmul_a : n₁ * d ∣ a := (hcop.coprime_dvd_right hd_n₂).mul_dvd_of_dvd_of_dvd
    (hg ▸ Nat.gcd_dvd_right (n₁ * n₂) a) (Nat.gcd_dvd_left a n₂)
  have hmul_gcd := Nat.dvd_gcd (Nat.mul_dvd_mul_left n₁ hd_n₂) hmul_a; rw [← hg] at hmul_gcd
  have hd_le : d ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using Nat.le_of_dvd hn₁ hmul_gcd) hn₁
  have hd_pos : 0 < d := by
    by_contra hd0; have h0 : d = 0 := by omega
    have hn₂0 : n₂ = 0 := zero_dvd_iff.mp (h0 ▸ hd_n₂)
    have ha0 : a = 0 := (Nat.gcd_eq_zero_iff.mp h0).1; subst hn₂0 ha0; simp at hg; omega
  rw [Nat.Coprime]; change d = 1; omega
private def quarticCirculantIsoBoxProdOfGcd {n' n₁ n₂ a₁ a₂ : ℕ}
    (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂) (hn' : n' = n₁ * n₂)
    (hg₁ : n₁ = Nat.gcd n' a₁) (hg₂ : n₂ = Nat.gcd n' a₂) (hcop : Nat.Coprime n₁ n₂) :
    quarticCirculant n' a₁ a₂ ≃g SimpleGraph.cycleGraph n₁ □ SimpleGraph.cycleGraph n₂ := by
  subst hn'; have : NeZero n₁ := ⟨by omega⟩; have : NeZero n₂ := ⟨by omega⟩
  have hcop_a₁_n₂ := coprime_right_of_gcd_mul_eq_left (by omega) hg₁ hcop
  have hcop_a₂_n₁ := coprime_right_of_gcd_mul_eq_left (by omega) (by rwa [mul_comm] at hg₂)
    hcop.symm
  let u₁ : (ZMod n₁)ˣ := (ZMod.unitOfCoprime a₂ hcop_a₂_n₁)⁻¹
  let u₂ : (ZMod n₂)ˣ := (ZMod.unitOfCoprime a₁ hcop_a₁_n₂)⁻¹
  let crt : ZMod (n₁ * n₂) ≃+* ZMod n₁ × ZMod n₂ := ZMod.chineseRemainder hcop
  let ψ : ZMod (n₁ * n₂) ≃ ZMod n₁ × ZMod n₂ :=
    ⟨fun x ↦ (u₁.val * (crt x).1, u₂.val * (crt x).2),
      fun p ↦ crt.symm ((↑u₁⁻¹ : ZMod n₁) * p.1, (↑u₂⁻¹ : ZMod n₂) * p.2),
      fun x ↦ by simp only [← mul_assoc, Units.inv_mul, one_mul, Prod.mk.eta,
        RingEquiv.symm_apply_apply],
      fun ⟨_, _⟩ ↦ by simp only [RingEquiv.apply_symm_apply, ← mul_assoc, Units.mul_inv, one_mul]⟩
  have hψ_sub (x y : ZMod (n₁ * n₂)) : ψ (x - y) = ψ x - ψ y := by
    change (u₁.val * (crt (x - y)).1, u₂.val * (crt (x - y)).2) =
      (u₁.val * (crt x).1 - u₁.val * (crt y).1, u₂.val * (crt x).2 - u₂.val * (crt y).2)
    rw [map_sub crt]; ext <;> dsimp <;> ring
  have hψ_nat (m : ℕ) :
      ψ (m : ZMod (n₁ * n₂)) = (u₁.val * (m : ZMod n₁), u₂.val * (m : ZMod n₂)) := by
    change (u₁.val * (crt _).1, u₂.val * (crt _).2) = _; rw [map_natCast crt]; rfl
  have hψ_zero : ψ 0 = (0, 0) := by simpa using hψ_nat 0
  have hψ_a₁ : ψ (a₁ : ZMod (n₁ * n₂)) = (0, 1) := by
    rw [hψ_nat, (ZMod.natCast_eq_zero_iff a₁ n₁).mpr (hg₁ ▸ Nat.gcd_dvd_right _ _), mul_zero,
      show u₂.val * (a₁ : ZMod n₂) = 1 from Units.inv_mul (ZMod.unitOfCoprime a₁ hcop_a₁_n₂)]
  have hψ_a₂ : ψ (a₂ : ZMod (n₁ * n₂)) = (1, 0) := by
    rw [hψ_nat, (ZMod.natCast_eq_zero_iff a₂ n₂).mpr (hg₂ ▸ Nat.gcd_dvd_right _ _), mul_zero,
      show u₁.val * (a₂ : ZMod n₁) = 1 from Units.inv_mul (ZMod.unitOfCoprime a₂ hcop_a₂_n₁)]
  have h1_n₁ : (1 : ZMod n₁) ≠ 0 := by have : Fact (1 < n₁) := ⟨by omega⟩; exact one_ne_zero
  have h1_n₂ : (1 : ZMod n₂) ≠ 0 := by have : Fact (1 < n₂) := ⟨by omega⟩; exact one_ne_zero
  refine ⟨⟨fun x ↦ (zmodFinEquiv n₁ (ψ x).1, zmodFinEquiv n₂ (ψ x).2),
    fun p ↦ ψ.symm ((zmodFinEquiv n₁).symm p.1, (zmodFinEquiv n₂).symm p.2),
    fun x ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩, fun {x y} ↦ ?_⟩
  dsimp only [Equiv.coe_fn_mk]
  rw [SimpleGraph.boxProd_adj, cycleGraph_adj_zmodFinEquiv hn₁, cycleGraph_adj_zmodFinEquiv hn₂,
    zmodFinEquiv_eq_zero_iff, zmodFinEquiv_eq_zero_iff, quarticCirculant_adj]
  simp only [← Prod.fst_sub, ← Prod.snd_sub, ← hψ_sub]
  rw [show (x ≠ y) ↔ ψ (x - y) ≠ (0, 0) by
      rw [← hψ_zero, ne_eq, ne_eq, ψ.apply_eq_iff_eq, sub_eq_zero],
    ← ψ.apply_eq_iff_eq (x := x - y), ← ψ.apply_eq_iff_eq (x := x - y),
    ← ψ.apply_eq_iff_eq (x := y - x), ← ψ.apply_eq_iff_eq (x := y - x),
    hψ_a₁, hψ_a₂, show ψ (y - x) = -ψ (x - y) by rw [hψ_sub, hψ_sub]; abel]
  simp only [ne_eq, Prod.ext_iff, Prod.fst_neg, Prod.snd_neg, neg_eq_zero]
  refine ⟨?_, by tauto⟩
  rintro ((⟨h1 | h1, h2⟩) | (⟨h2 | h2, h1⟩))
  · exact ⟨fun h0 ↦ h1_n₁ (h1 ▸ h0.1), Or.inr (Or.inl ⟨h1, h2⟩)⟩
  · exact ⟨fun h0 ↦ h1_n₁ (by rw [h0.1, neg_zero] at h1; exact h1.symm),
      Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))⟩
  · exact ⟨fun h0 ↦ h1_n₂ (h2 ▸ h0.2), Or.inl ⟨h1, h2⟩⟩
  · exact ⟨fun h0 ↦ h1_n₂ (by rw [h0.2, neg_zero] at h2; exact h2.symm),
      Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))⟩
private lemma zmod_natCast_ne_zero {m a : ℕ} (ha1 : 1 ≤ a) (ha2 : a < m) : (a : ZMod m) ≠ 0 :=
  fun h0 ↦ absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff a m).mp h0)) (by omega)
private lemma isEdgeFactorDecomp_quarticCirculant {m a₁ a₂ : ℕ}
    (ha₁ : 1 ≤ a₁) (hne : a₁ ≠ a₂) (ha₁' : 2 * a₁ < m) (ha₂' : 2 * a₂ < m) :
    IsEdgeFactorDecomp (quarticCirculant m a₁ a₂)
      (SimpleGraph.circulantGraph {(a₁ : ZMod m)})
      (SimpleGraph.circulantGraph {(a₂ : ZMod m)}) := by
  have : NeZero m := ⟨by omega⟩
  have ha_ne_b : (a₁ : ZMod m) ≠ (a₂ : ZMod m) := fun h ↦ hne (by
    rw [← ZMod.val_natCast_of_lt (n := m) (by omega : a₁ < m),
      ← ZMod.val_natCast_of_lt (n := m) (by omega : a₂ < m), h])
  have ha_ne_neg_b : (a₁ : ZMod m) ≠ -(a₂ : ZMod m) := fun h ↦
    zmod_natCast_ne_zero (m := m) (a := a₁ + a₂) (by omega) (by omega) (by push_cast; rw [h]; ring)
  rw [isEdgeFactorDecomp_iff]
  refine ⟨fun u v ↦ by
    simp only [quarticCirculant_adj, SimpleGraph.circulantGraph_adj, Set.mem_singleton_iff]
    tauto, fun u v ⟨h1, h2⟩ ↦ ?_⟩
  simp only [SimpleGraph.circulantGraph_adj, Set.mem_singleton_iff] at h1 h2
  rcases h1.2 with h1 | h1 <;> rcases h2.2 with h2 | h2
  · exact ha_ne_b (h1.symm.trans h2)
  · exact ha_ne_neg_b (by rw [← h1, ← h2]; ring)
  · exact ha_ne_neg_b (by rw [← h1, ← h2]; ring)
  · exact ha_ne_b (h1.symm.trans h2)
private lemma hasAlternatingSquares_quarticCirculant {m a₁ a₂ : ℕ}
    (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) (hne : a₁ ≠ a₂) (ha₁' : 2 * a₁ < m) (ha₂' : 2 * a₂ < m) :
    HasAlternatingSquares (quarticCirculant m a₁ a₂)
      (SimpleGraph.circulantGraph {(a₁ : ZMod m)})
      (SimpleGraph.circulantGraph {(a₂ : ZMod m)}) := by
  have htwo {a : ℕ} (ha : 1 ≤ a) (ham : 2 * a < m) (u : ZMod m) :
      ∃ v₁ v₂ : ZMod m, v₁ ≠ v₂ ∧ (SimpleGraph.circulantGraph {(a : ZMod m)}).Adj u v₁ ∧
        (SimpleGraph.circulantGraph {(a : ZMod m)}).Adj u v₂ := by
    have ha0 : (a : ZMod m) ≠ 0 := zmod_natCast_ne_zero ha (by omega)
    have ha2 : 2 * (a : ZMod m) ≠ 0 := by
      simpa [Nat.cast_mul] using zmod_natCast_ne_zero (m := m) (a := 2 * a) (by omega) ham
    refine ⟨u + (a : ZMod m), u - (a : ZMod m), fun h ↦ ha2 (by
      calc 2 * (a : ZMod m) = (u + (a : ZMod m)) - (u - (a : ZMod m)) := by ring
        _ = 0 := sub_eq_zero.mpr h), ?_, ?_⟩ <;>
      simp only [SimpleGraph.circulantGraph_adj, Set.mem_singleton_iff]
    · exact ⟨fun h ↦ ha0 (by simpa using (congrArg (· - u) h).symm),
        Or.inr (add_sub_cancel_left u _)⟩
    · exact ⟨fun h ↦ ha0 (sub_eq_self.mp h.symm), Or.inl (sub_sub_cancel u _)⟩
  rw [hasAlternatingSquares_iff]
  refine ⟨isEdgeFactorDecomp_quarticCirculant ha₁ hne ha₁' ha₂',
    htwo ha₁ ha₁', htwo ha₂ ha₂', fun u v w huv huw ↦ ⟨v + w - u, ?_, ?_⟩⟩
  · simp only [SimpleGraph.circulantGraph_adj, Set.mem_singleton_iff] at huw ⊢
    refine ⟨fun h ↦ huw.1 (by calc u = v - (v + w - u) + w := by ring
      _ = v - v + w := by rw [← h]
      _ = w := by ring), ?_⟩
    rw [show v - (v + w - u) = u - w by ring, show v + w - u - v = w - u by ring]; exact huw.2
  · simp only [SimpleGraph.circulantGraph_adj, Set.mem_singleton_iff] at huv ⊢
    refine ⟨fun h ↦ huv.1 (by calc u = w - (v + w - u) + v := by ring
      _ = w - w + v := by rw [← h]
      _ = v := by ring), ?_⟩
    rw [show w - (v + w - u) = u - v by ring, show v + w - u - w = v - u by ring]; exact huv.2
private lemma c4OnEdge_quarticCirculant_of_circulant_left {m a₁ a₂ : ℕ} [NeZero m]
    {u v : ZMod m} (huv : (SimpleGraph.circulantGraph {(a₁ : ZMod m)}).Adj u v) :
    c4OnEdge (quarticCirculant m a₁ a₂) u v =
      c4OnEdge (quarticCirculant m a₁ a₂) 0 (a₁ : ZMod m) := by
  simp only [SimpleGraph.circulantGraph_adj, Set.mem_singleton_iff] at huv
  rcases huv.2 with h | h
  · rw [c4OnEdge_symm, sub_eq_iff_eq_add.mp h]
    simpa only [quarticCirculantTranslate_apply, zero_add] using
      c4OnEdge_map (quarticCirculantTranslate (a := a₁) (b := a₂) v) 0 (a₁ : ZMod m)
  · rw [sub_eq_iff_eq_add.mp h]
    simpa only [quarticCirculantTranslate_apply, zero_add] using
      c4OnEdge_map (quarticCirculantTranslate (a := a₁) (b := a₂) u) 0 (a₁ : ZMod m)
private lemma c4OnEdge_quarticCirculant_of_circulant_right {m a₁ a₂ : ℕ} [NeZero m]
    {u v : ZMod m} (huv : (SimpleGraph.circulantGraph {(a₂ : ZMod m)}).Adj u v) :
    c4OnEdge (quarticCirculant m a₁ a₂) u v =
      c4OnEdge (quarticCirculant m a₁ a₂) 0 (a₂ : ZMod m) := by
  have h1 := c4OnEdge_map (quarticCirculantComm m a₁ a₂) u v
  have h2 := c4OnEdge_map (quarticCirculantComm m a₁ a₂) 0 (a₂ : ZMod m)
  simp only [quarticCirculantComm_apply] at h1 h2
  rw [← h1, ← h2]; exact c4OnEdge_quarticCirculant_of_circulant_left huv
private lemma card_connectedComponent_circulantGraph_singleton {n' : ℕ} (hn' : 1 ≤ n') (a : ℕ) :
    Nat.card (SimpleGraph.circulantGraph {(a : ZMod n')}).ConnectedComponent = Nat.gcd n' a := by
  let d := Nat.gcd n' a
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left a hn'
  have : NeZero n' := ⟨by omega⟩; have : NeZero d := ⟨by omega⟩
  let π : ZMod n' →+* ZMod d := ZMod.castHom (Nat.gcd_dvd_left n' a) (ZMod d)
  have hπ_a : π (a : ZMod n') = 0 := by
    rw [map_natCast]; exact (ZMod.natCast_eq_zero_iff a d).mpr (Nat.gcd_dvd_right n' a)
  let G := SimpleGraph.circulantGraph {(a : ZMod n')}
  have hwalk : ∀ {x y : ZMod n'}, G.Walk x y → π x = π y := by
    intro x y w; induction w with
    | nil => rfl
    | cons hadj _ ih =>
      rw [← ih]; simp only [G, SimpleGraph.circulantGraph_adj, Set.mem_singleton_iff] at hadj
      rcases hadj.2 with h | h <;>
        (have hm := congrArg π h; simp only [map_sub, hπ_a, sub_eq_zero] at hm)
      · exact hm
      · exact hm.symm
  have hreach_zsmul : ∀ (m : ℤ) (x : ZMod n'), G.Reachable x (x + m • (a : ZMod n')) := by
    by_cases ha0 : (a : ZMod n') = 0
    · intro m x; simp [ha0]
    · have hnat (s : ZMod n') (hs : s = (a : ZMod n') ∨ -s = (a : ZMod n')) (hs0 : s ≠ 0)
          (t : ℕ) (x : ZMod n') : G.Reachable x (x + t • s) := by
        induction t with
        | zero => simp
        | succ t ih =>
          rw [succ_nsmul, ← add_assoc]; let y₀ := x + t • s
          refine ih.trans (SimpleGraph.Adj.reachable ?_)
          simp only [G, SimpleGraph.circulantGraph_adj, Set.mem_singleton_iff]
          exact ⟨fun h ↦ hs0 (by calc s = (y₀ + s) - y₀ := by ring
              _ = y₀ - y₀ := by rw [← h]
              _ = 0 := sub_self _),
            by rw [show y₀ - (y₀ + s) = -s by ring, show y₀ + s - y₀ = s by ring]; exact hs.symm⟩
      rintro (t | t) x
      · simpa using hnat (a : ZMod n') (Or.inl rfl) ha0 t x
      · rw [show Int.negSucc t • (a : ZMod n') = (t + 1) • (-(a : ZMod n')) by
          rw [negSucc_zsmul, ← smul_neg]]
        exact hnat (-(a : ZMod n')) (Or.inr (neg_neg _)) (neg_ne_zero.mpr ha0) (t + 1) x
  have hd_span : (d : ZMod n') = (Nat.gcdB n' a : ℤ) • (a : ZMod n') := by
    have hc := congrArg (Int.cast : ℤ → ZMod n') (Nat.gcd_eq_gcd_ab n' a)
    push_cast at hc; rw [ZMod.natCast_self, zero_mul, zero_add, mul_comm] at hc
    simpa only [zsmul_eq_mul] using hc
  have hreach_of_eq : ∀ {x y : ZMod n'}, π x = π y → G.Reachable x y := fun {x y} hxy ↦ by
    obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff (y - x).val d).mp (by
      rw [← map_natCast π, ZMod.natCast_zmod_val, map_sub, hxy, sub_self])
    have h1 : y - x = (q : ZMod n') * ((Nat.gcdB n' a : ℤ) • (a : ZMod n')) := by
      rw [← hd_span, ← ZMod.natCast_zmod_val (y - x), hq, Nat.cast_mul, mul_comm]
    have hyx : y = x + ((q : ℤ) * Nat.gcdB n' a) • (a : ZMod n') := by
      calc y = x + (y - x) := by ring
        _ = x + (q : ZMod n') * ((Nat.gcdB n' a : ℤ) • (a : ZMod n')) := by rw [h1]
        _ = x + ((q : ℤ) * Nat.gcdB n' a) • (a : ZMod n') := by
          simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_assoc]
    rw [hyx]; exact hreach_zsmul _ x
  let e : G.ConnectedComponent ≃ ZMod d :=
    ⟨ConnectedComponent.lift π fun _ _ p _ ↦ hwalk p, fun c ↦ G.connectedComponentMk (c.val : _),
      ConnectedComponent.ind fun x ↦ by
        simp only [ConnectedComponent.lift_mk, ConnectedComponent.eq]
        exact hreach_of_eq (by rw [map_natCast, ZMod.natCast_zmod_val]),
      fun c ↦ by simp only [ConnectedComponent.lift_mk, map_natCast, ZMod.natCast_zmod_val]⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]
private lemma not_iso_quarticCirculant_sixteen_boxProd_four_lt {a₁ a₂ : ℕ}
    (ha₁ : 1 ≤ a₁) (hlt : a₁ < a₂) (ha₂' : 2 * a₂ < 16) (hm₁ : a₁ % 2 = 1) (hm₂ : a₂ % 2 = 1)
    (φ : quarticCirculant 16 a₁ a₂ ≃g SimpleGraph.cycleGraph 4 □ SimpleGraph.cycleGraph 4) :
    False := by
  have hex : ∃ z w₁ w₂ w₃ : ZMod 16, z ≠ 0 ∧ w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₂ ≠ w₃ ∧
      (quarticCirculant 16 a₁ a₂).Adj 0 w₁ ∧ (quarticCirculant 16 a₁ a₂).Adj 0 w₂ ∧
      (quarticCirculant 16 a₁ a₂).Adj 0 w₃ ∧ (quarticCirculant 16 a₁ a₂).Adj z w₁ ∧
      (quarticCirculant 16 a₁ a₂).Adj z w₂ ∧ (quarticCirculant 16 a₁ a₂).Adj z w₃ := by
    have h6 : (a₁ = 1 ∧ a₂ = 3) ∨ (a₁ = 1 ∧ a₂ = 5) ∨ (a₁ = 1 ∧ a₂ = 7) ∨
        (a₁ = 3 ∧ a₂ = 5) ∨ (a₁ = 3 ∧ a₂ = 7) ∨ (a₁ = 5 ∧ a₂ = 7) := by omega
    rcases h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨2, 1, 3, 15, by simp only [quarticCirculant_adj]; decide⟩
    · exact ⟨6, 1, 5, 11, by simp only [quarticCirculant_adj]; decide⟩
    · exact ⟨8, 1, 7, 15, by simp only [quarticCirculant_adj]; decide⟩
    · exact ⟨8, 3, 5, 13, by simp only [quarticCirculant_adj]; decide⟩
    · exact ⟨6, 3, 9, 13, by simp only [quarticCirculant_adj]; decide⟩
    · exact ⟨14, 5, 7, 9, by simp only [quarticCirculant_adj]; decide⟩
  obtain ⟨z, w₁, w₂, w₃, hz0, hw12, hw13, hw23, h01, h02, h03, hz1, hz2, hz3⟩ := hex
  let H := SimpleGraph.cycleGraph 4 □ SimpleGraph.cycleGraph 4
  let τ : Fin 4 × Fin 4 → Fin 4 × Fin 4 := fun p ↦ (p.1 - (φ 0).1, p.2 - (φ 0).2)
  have hτ_inj : Function.Injective τ := fun p q h ↦
    Prod.ext (sub_left_inj.mp (congrArg Prod.fst h)) (sub_left_inj.mp (congrArg Prod.snd h))
  have hτ_adj {p q : Fin 4 × Fin 4} (hpq : H.Adj p q) : H.Adj (τ p) (τ q) := by
    have hsub4 {i j c : Fin 4} (hc : (SimpleGraph.cycleGraph 4).Adj i j) :
        (SimpleGraph.cycleGraph 4).Adj (i - c) (j - c) := by
      simpa only [SimpleGraph.cycleGraph_adj, sub_sub_sub_cancel_right] using hc
    rcases SimpleGraph.boxProd_adj.mp hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact SimpleGraph.boxProd_adj.mpr (Or.inl ⟨hsub4 h1, congrArg (· - (φ 0).2) h2⟩)
    · exact SimpleGraph.boxProd_adj.mpr (Or.inr ⟨hsub4 h1, congrArg (· - (φ 0).1) h2⟩)
  have hτ0 : τ (φ 0) = (0, 0) := Prod.ext (sub_self _) (sub_self _)
  let q := τ (φ z); let u₁ := τ (φ w₁); let u₂ := τ (φ w₂); let u₃ := τ (φ w₃)
  have hq0 : q ≠ (0, 0) := fun h ↦ hz0 (φ.injective (hτ_inj (h.trans hτ0.symm)))
  have hu12 : u₁ ≠ u₂ := fun h ↦ hw12 (φ.injective (hτ_inj h))
  have hu13 : u₁ ≠ u₃ := fun h ↦ hw13 (φ.injective (hτ_inj h))
  have hu23 : u₂ ≠ u₃ := fun h ↦ hw23 (φ.injective (hτ_inj h))
  have hq1 := hτ_adj (φ.map_rel_iff.mpr hz1); have hq2 := hτ_adj (φ.map_rel_iff.mpr hz2)
  have hq3 := hτ_adj (φ.map_rel_iff.mpr hz3)
  have h0_mem : ∀ u : Fin 4 × Fin 4, H.Adj (0, 0) u →
      (u = (1, 0) ∨ u = (3, 0)) ∨ (u = (0, 1) ∨ u = (0, 3)) := by decide
  have hno_h : ∀ p : Fin 4 × Fin 4, p ≠ (0, 0) → H.Adj p (1, 0) → H.Adj p (3, 0) →
      ∀ v : Fin 4 × Fin 4, v = (0, 1) ∨ v = (0, 3) → ¬ H.Adj p v := by decide
  have hno_v : ∀ p : Fin 4 × Fin 4, p ≠ (0, 0) → H.Adj p (0, 1) → H.Adj p (0, 3) →
      ∀ v : Fin 4 × Fin 4, v = (1, 0) ∨ v = (3, 0) → ¬ H.Adj p v := by decide
  have hpair {r s a b : Fin 4 × Fin 4} (hne : a ≠ b) (ha : a = r ∨ a = s) (hb : b = r ∨ b = s)
      (hqa : H.Adj q a) (hqb : H.Adj q b) : H.Adj q r ∧ H.Adj q s := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hne
    · exact ⟨hqa, hqb⟩
    · exact ⟨hqb, hqa⟩
    · exact absurd rfl hne
  have hpig {r s a b c : Fin 4 × Fin 4} (h12 : a ≠ b) (h13 : a ≠ c) (h23 : b ≠ c)
      (ha : a = r ∨ a = s) (hb : b = r ∨ b = s) (hc : c = r ∨ c = s) : False := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      first | exact h12 rfl | exact h13 rfl | exact h23 rfl
  rcases h0_mem u₁ (hτ0 ▸ hτ_adj (φ.map_rel_iff.mpr h01)) with h1 | h1 <;>
    rcases h0_mem u₂ (hτ0 ▸ hτ_adj (φ.map_rel_iff.mpr h02)) with h2 | h2 <;>
    rcases h0_mem u₃ (hτ0 ▸ hτ_adj (φ.map_rel_iff.mpr h03)) with h3 | h3
  · exact hpig hu12 hu13 hu23 h1 h2 h3
  · obtain ⟨a, b⟩ := hpair hu12 h1 h2 hq1 hq2; exact hno_h q hq0 a b u₃ h3 hq3
  · obtain ⟨a, b⟩ := hpair hu13 h1 h3 hq1 hq3; exact hno_h q hq0 a b u₂ h2 hq2
  · obtain ⟨a, b⟩ := hpair hu23 h2 h3 hq2 hq3; exact hno_v q hq0 a b u₁ h1 hq1
  · obtain ⟨a, b⟩ := hpair hu23 h2 h3 hq2 hq3; exact hno_h q hq0 a b u₁ h1 hq1
  · obtain ⟨a, b⟩ := hpair hu13 h1 h3 hq1 hq3; exact hno_v q hq0 a b u₂ h2 hq2
  · obtain ⟨a, b⟩ := hpair hu12 h1 h2 hq1 hq2; exact hno_v q hq0 a b u₃ h3 hq3
  · exact hpig hu12 hu13 hu23 h1 h2 h3
private lemma not_iso_quarticCirculant_sixteen_boxProd_four {a₁ a₂ : ℕ}
    (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) (hne : a₁ ≠ a₂) (ha₁' : 2 * a₁ < 16) (ha₂' : 2 * a₂ < 16)
    (φ : quarticCirculant 16 a₁ a₂ ≃g SimpleGraph.cycleGraph 4 □ SimpleGraph.cycleGraph 4) :
    False := by
  let H := SimpleGraph.cycleGraph 4 □ SimpleGraph.cycleGraph 4
  have hbip_H : H.IsBipartite := by
    let col : Fin 4 × Fin 4 → Fin 2 := fun p ↦ ⟨(p.1.val + p.2.val) % 2, Nat.mod_lt _ zero_lt_two⟩
    have hcyc : ∀ i j : Fin 4, (SimpleGraph.cycleGraph 4).Adj i j → i.val % 2 ≠ j.val % 2 := by
      decide
    refine ⟨SimpleGraph.Coloring.mk col fun {p q} hadj ↦ ?_⟩
    simp only [col, ne_eq, Fin.mk.injEq]
    rcases SimpleGraph.boxProd_adj.mp hadj with ⟨h1, _⟩ | ⟨h1, _⟩ <;> (have := hcyc _ _ h1; omega)
  have hconn_H : H.Connected := SimpleGraph.Connected.boxProd
    SimpleGraph.connected_cycleGraph_add_one SimpleGraph.connected_cycleGraph_add_one
  obtain ⟨ho₁, ho₂⟩ := (isBipartite_quarticCirculant_iff_of_connected
    (by omega : 3 ≤ 8) ha₁ (by omega) ha₂ (by omega) (φ.connected_iff.mpr hconn_H)).mp
      ((SimpleGraph.colorable_congr φ).mpr hbip_H)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_iso_quarticCirculant_sixteen_boxProd_four_lt ha₁ hlt ha₂'
      (Nat.odd_iff.mp ho₁) (Nat.odd_iff.mp ho₂) φ
  · exact not_iso_quarticCirculant_sixteen_boxProd_four_lt ha₂ hgt ha₁'
      (Nat.odd_iff.mp ho₂) (Nat.odd_iff.mp ho₁) ((quarticCirculantComm 16 a₂ a₁).trans φ)
private lemma factor_iso_of_distinct_boxProd_c4 {n' n₁ n₂ a₁ a₂ : ℕ} [NeZero n']
    (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂) (ha₁ : 1 ≤ a₁) (hne : a₁ ≠ a₂)
    (ha₁' : 2 * a₁ < n') (ha₂' : 2 * a₂ < n')
    (hc : (if n₁ = 4 then 3 else 2) ≠ (if n₂ = 4 then 3 else 2))
    (φ : quarticCirculant n' a₁ a₂ ≃g SimpleGraph.cycleGraph n₁ □ SimpleGraph.cycleGraph n₂) :
    (Nonempty (SimpleGraph.circulantGraph {(a₁ : ZMod n')} ≃g
        boxProdLeftSubgraph (SimpleGraph.cycleGraph n₁) (SimpleGraph.cycleGraph n₂)) ∧
      Nonempty (SimpleGraph.circulantGraph {(a₂ : ZMod n')} ≃g
        boxProdRightSubgraph (SimpleGraph.cycleGraph n₁) (SimpleGraph.cycleGraph n₂))) ∨
    (Nonempty (SimpleGraph.circulantGraph {(a₁ : ZMod n')} ≃g
        boxProdRightSubgraph (SimpleGraph.cycleGraph n₁) (SimpleGraph.cycleGraph n₂)) ∧
      Nonempty (SimpleGraph.circulantGraph {(a₂ : ZMod n')} ≃g
        boxProdLeftSubgraph (SimpleGraph.cycleGraph n₁) (SimpleGraph.cycleGraph n₂))) := by
  have : NeZero n₁ := ⟨by omega⟩; have : NeZero n₂ := ⟨by omega⟩
  let cL := if n₁ = 4 then 3 else 2; let cR := if n₂ = 4 then 3 else 2
  have hDG := isEdgeFactorDecomp_quarticCirculant ha₁ hne ha₁' ha₂'
  have hDH := isEdgeFactorDecomp_boxProd (SimpleGraph.cycleGraph n₁) (SimpleGraph.cycleGraph n₂)
  have hH₁_c4 {p q} (hpq) := c4OnEdge_boxProd_cycleGraph_left hn₁ hn₂ (p := p) (q := q) hpq
  have hH₂_c4 {p q} (hpq) := c4OnEdge_boxProd_cycleGraph_right hn₁ hn₂ (p := p) (q := q) hpq
  let ca₁ := c4OnEdge (quarticCirculant n' a₁ a₂) 0 (a₁ : ZMod n')
  let ca₂ := c4OnEdge (quarticCirculant n' a₁ a₂) 0 (a₂ : ZMod n')
  have hG₁_c4 {u v} (huv) := c4OnEdge_quarticCirculant_of_circulant_left (m := n') (a₁ := a₁)
    (a₂ := a₂) (u := u) (v := v) huv
  have hG₂_c4 {u v} (huv) := c4OnEdge_quarticCirculant_of_circulant_right (m := n') (a₁ := a₁)
    (a₂ := a₂) (u := u) (v := v) huv
  have hex_edge (p q : Fin n₁ × Fin n₂) (c : ℕ)
      (hadj : (SimpleGraph.cycleGraph n₁ □ SimpleGraph.cycleGraph n₂).Adj p q)
      (hc_eq : c4OnEdge (SimpleGraph.cycleGraph n₁ □ SimpleGraph.cycleGraph n₂) p q = c) :
      c = ca₁ ∨ c = ca₂ := by
    have hmap := hc_eq.symm.trans (c4OnEdge_map φ.symm p q).symm
    exact (((isEdgeFactorDecomp_iff.mp hDG).1 _ _).mp (φ.symm.map_rel_iff.mpr hadj)).imp
      (fun h1 ↦ hmap.trans (hG₁_c4 h1)) (fun h2 ↦ hmap.trans (hG₂_c4 h2))
  let p₀ : Fin n₁ × Fin n₂ := (⟨0, by omega⟩, ⟨0, by omega⟩)
  have hpL : (boxProdLeftSubgraph (SimpleGraph.cycleGraph n₁) (SimpleGraph.cycleGraph n₂)).Adj
      p₀ ((⟨0, by omega⟩ : Fin n₁) + 1, ⟨0, by omega⟩) :=
    boxProdLeftSubgraph_adj.mpr ⟨TauCeti.cycleGraph_adj_add_one hn₁ _, rfl⟩
  have hpR : (boxProdRightSubgraph (SimpleGraph.cycleGraph n₁) (SimpleGraph.cycleGraph n₂)).Adj
      p₀ (⟨0, by omega⟩, (⟨0, by omega⟩ : Fin n₂) + 1) :=
    boxProdRightSubgraph_adj.mpr ⟨TauCeti.cycleGraph_adj_add_one hn₂ _, rfl⟩
  have hexL := hex_edge _ _ cL (((isEdgeFactorDecomp_iff.mp hDH).1 _ _).mpr (Or.inl hpL))
    (hH₁_c4 hpL)
  have hexR := hex_edge _ _ cR (((isEdgeFactorDecomp_iff.mp hDH).1 _ _).mpr (Or.inr hpR))
    (hH₂_c4 hpR)
  rcases (by omega : (ca₁ = cL ∧ ca₂ = cR) ∨ (ca₂ = cL ∧ ca₁ = cR)) with ⟨hc1, hc2⟩ | ⟨hc2, hc1⟩
  · exact Or.inl (nonempty_factor_iso_of_distinct_c4 hDG hDH hc
      (fun _ _ h ↦ (hG₁_c4 h).trans hc1) (fun _ _ h ↦ (hG₂_c4 h).trans hc2)
      (fun _ _ ↦ hH₁_c4) (fun _ _ ↦ hH₂_c4) φ)
  · obtain ⟨e2, e1⟩ := nonempty_factor_iso_of_distinct_c4 hDG.symm hDH hc
      (fun _ _ h ↦ (hG₂_c4 h).trans hc2) (fun _ _ h ↦ (hG₁_c4 h).trans hc1)
      (fun _ _ ↦ hH₁_c4) (fun _ _ ↦ hH₂_c4) φ
    exact Or.inr ⟨e1, e2⟩

/-- **Bogdanowicz's Theorem**: for `3 ≤ n₁`, `3 ≤ n₂`, and distinct positive jumps `a₁ ≠ a₂`
with `2 * a₁ < n'` and `2 * a₂ < n'`, `quarticCirculant n' a₁ a₂` is isomorphic to
`cycleGraph n₁ □ cycleGraph n₂` iff `n' = n₁ * n₂`, `(n₁, n₂)` equals `(gcd n' a₁, gcd n' a₂)`
or `(gcd n' a₂, gcd n' a₁)`, and `Nat.Coprime n₁ n₂`. -/
theorem quarticCirculant_iso_boxProd_cycleGraph_iff {n' n₁ n₂ a₁ a₂ : ℕ}
    (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂) (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) (hne : a₁ ≠ a₂)
    (ha₁' : 2 * a₁ < n') (ha₂' : 2 * a₂ < n') :
    Nonempty (quarticCirculant n' a₁ a₂ ≃g
      SimpleGraph.cycleGraph n₁ □ SimpleGraph.cycleGraph n₂) ↔
      n' = n₁ * n₂ ∧ ((n₁ = Nat.gcd n' a₁ ∧ n₂ = Nat.gcd n' a₂) ∨
        (n₁ = Nat.gcd n' a₂ ∧ n₂ = Nat.gcd n' a₁)) ∧ Nat.Coprime n₁ n₂ := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, ?_⟩
  · have : NeZero n' := ⟨by omega⟩
    have hn' : n' = n₁ * n₂ := by
      simpa only [ZMod.card, Fintype.card_prod, Fintype.card_fin] using Fintype.card_congr φ.toEquiv
    have hconn_cyc {m : ℕ} (hm : 3 ≤ m) : (SimpleGraph.cycleGraph m).Connected := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact SimpleGraph.connected_cycleGraph_add_one
    have hconn_G : (quarticCirculant n' a₁ a₂).Connected :=
      φ.connected_iff.mpr (SimpleGraph.Connected.boxProd (hconn_cyc hn₁) (hconn_cyc hn₂))
    have ha₁_mod : a₁ % n' ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hgcd_one : Nat.gcd n' (Nat.gcd a₁ a₂) = 1 :=
      (connected_quarticCirculant_iff (by omega) (Or.inl ha₁_mod)).mp hconn_G
    have hfactor :
        (Nonempty (SimpleGraph.circulantGraph {(a₁ : ZMod n')} ≃g
            boxProdLeftSubgraph (SimpleGraph.cycleGraph n₁) (SimpleGraph.cycleGraph n₂)) ∧
          Nonempty (SimpleGraph.circulantGraph {(a₂ : ZMod n')} ≃g
            boxProdRightSubgraph (SimpleGraph.cycleGraph n₁) (SimpleGraph.cycleGraph n₂))) ∨
        (Nonempty (SimpleGraph.circulantGraph {(a₁ : ZMod n')} ≃g
            boxProdRightSubgraph (SimpleGraph.cycleGraph n₁) (SimpleGraph.cycleGraph n₂)) ∧
          Nonempty (SimpleGraph.circulantGraph {(a₂ : ZMod n')} ≃g
            boxProdLeftSubgraph (SimpleGraph.cycleGraph n₁) (SimpleGraph.cycleGraph n₂))) := by
      by_cases h4₁ : n₁ = 4 <;> by_cases h4₂ : n₂ = 4
      · subst h4₁ h4₂; subst hn'
        exact False.elim (not_iso_quarticCirculant_sixteen_boxProd_four ha₁ ha₂ hne ha₁' ha₂' φ)
      · exact factor_iso_of_distinct_boxProd_c4 hn₁ hn₂ ha₁ hne ha₁' ha₂' (by simp [h4₁, h4₂]) φ
      · exact factor_iso_of_distinct_boxProd_c4 hn₁ hn₂ ha₁ hne ha₁' ha₂' (by simp [h4₁, h4₂]) φ
      · have hDH := isEdgeFactorDecomp_boxProd (SimpleGraph.cycleGraph n₁)
          (SimpleGraph.cycleGraph n₂)
        have hc4H (p q) (hpq : (SimpleGraph.cycleGraph n₁ □ SimpleGraph.cycleGraph n₂).Adj p q) :
            c4OnEdge (SimpleGraph.cycleGraph n₁ □ SimpleGraph.cycleGraph n₂) p q = 2 :=
          (((isEdgeFactorDecomp_iff.mp hDH).1 p q).mp hpq).elim
            (fun hL ↦ by simpa [h4₁] using c4OnEdge_boxProd_cycleGraph_left hn₁ hn₂ hL)
            (fun hR ↦ by simpa [h4₂] using c4OnEdge_boxProd_cycleGraph_right hn₁ hn₂ hR)
        exact nonempty_factor_iso_of_alternating_squares hconn_G
          (hasAlternatingSquares_quarticCirculant ha₁ ha₂ hne ha₁' ha₂')
          (hasAlternatingSquares_boxProd_cycleGraph hn₁ hn₂)
          (fun u v huv ↦ (c4OnEdge_map φ u v).symm.trans (hc4H _ _ (φ.map_rel_iff.mpr huv))) hc4H φ
    have hcc {a b : ℕ}
        (eL : SimpleGraph.circulantGraph {(a : ZMod n')} ≃g
          boxProdLeftSubgraph (SimpleGraph.cycleGraph n₁) (SimpleGraph.cycleGraph n₂))
        (eR : SimpleGraph.circulantGraph {(b : ZMod n')} ≃g
          boxProdRightSubgraph (SimpleGraph.cycleGraph n₁) (SimpleGraph.cycleGraph n₂)) :
        n₁ = Nat.gcd n' b ∧ n₂ = Nat.gcd n' a := by
      have hc1 := Nat.card_congr eL.connectedComponentEquiv
      have hc2 := Nat.card_congr eR.connectedComponentEquiv
      rw [card_connectedComponent_circulantGraph_singleton (by omega) a,
        card_connectedComponent_boxProdLeftSubgraph_cycleGraph (by omega)] at hc1
      rw [card_connectedComponent_circulantGraph_singleton (by omega) b,
        card_connectedComponent_boxProdRightSubgraph_cycleGraph (by omega)] at hc2
      exact ⟨hc2.symm, hc1.symm⟩
    have hgcd_pair := hfactor.elim (fun ⟨⟨e1⟩, ⟨e2⟩⟩ ↦ Or.inr (hcc e1 e2))
      fun ⟨⟨e1⟩, ⟨e2⟩⟩ ↦ Or.inl (hcc e2 e1)
    have hcomm_gcd (x y z : ℕ) : Nat.gcd (Nat.gcd x y) (Nat.gcd x z) = Nat.gcd x (Nat.gcd y z) := by
      rw [Nat.gcd_assoc, ← Nat.gcd_assoc y x z, Nat.gcd_comm y x, Nat.gcd_assoc,
        ← Nat.gcd_assoc x x, Nat.gcd_self]
    exact ⟨hn', hgcd_pair, by
      rw [Nat.Coprime]; rcases hgcd_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hcomm_gcd, hgcd_one]
      · rw [Nat.gcd_comm, hcomm_gcd, hgcd_one]⟩
  · rintro ⟨hn', (⟨hg₁, hg₂⟩ | ⟨hg₁, hg₂⟩), hcop⟩
    · exact ⟨quarticCirculantIsoBoxProdOfGcd hn₁ hn₂ hn' hg₁ hg₂ hcop⟩
    · exact ⟨(quarticCirculantComm n' a₁ a₂).trans
        (quarticCirculantIsoBoxProdOfGcd hn₁ hn₂ hn' hg₁ hg₂ hcop)⟩

end Papers.arxiv_2111_05725
