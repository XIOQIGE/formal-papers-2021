module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Protasov, "Coarse selectors of
   graphs", arXiv:2104.10654, https://arxiv.org/abs/2104.10654. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2104_10654.SelectorClaims

/-!
# Counterexample to Literal Endpoint-Ball Radius in Claim 3

Constructs an explicit `29`-vertex connected simple graph with a linear-order `2`-selector of
modulus `r = 2` and a `1`-step vertex chain (`p = 1 < r`) demonstrating that Claim 3's literal
`B(z_0, p + r)` / `B(z_m, p + r)` hypothesis fails when `p < r`, complementing the sharp
`2(p + r)` bound in `Papers.arxiv_2104_10654.SelectorClaims`.

## Main declarations

- `Papers.arxiv_2104_10654.claim3_counterexample_of_lt_modulus`: explicit connected graph,
  `2`-selector of minimal modulus `2`, and `1`-step chain where `p + r` disjointness fails to
  localize the nearest chain vertex to the endpoints.

## Source correspondence

- Paper: Igor Protasov, *Coarse selectors of graphs*, `arXiv:2104.10654` (`main.tex`).
- Section 2, Claim 3 (`main.tex:369-381`): `claim3_counterexample_of_lt_modulus`.
-/

public section

namespace Papers.arxiv_2104_10654

open Set CoarseSpace SimpleGraph
open scoped NNReal ENNReal Papers.arxiv_2104_10654

section Claim3Counterexample

private abbrev FVert := Fin 3 ⊕ (Fin 9 ⊕ Fin 17)

private def fv : FVert := .inl ⟨0, by omega⟩
private def fw1 : FVert := .inl ⟨1, by omega⟩
private def fx0 : FVert := .inl ⟨2, by omega⟩
private def fy (i : Fin 9) : FVert := .inr (.inl i)
private def fz (i : Fin 17) : FVert := .inr (.inr i)

private def fGraphAdj : FVert → FVert → Prop
  | .inl a, .inl b => Nat.dist a.1 b.1 = 1
  | .inl a, .inr (.inl _) => a.1 = 2
  | .inr (.inl _), .inl a => a.1 = 2
  | .inr (.inl i), .inr (.inr j) => i.1 = j.1
  | .inr (.inr j), .inr (.inl i) => i.1 = j.1
  | .inr (.inr j), .inr (.inr k) => Nat.dist j.1 k.1 = 1
  | _, _ => False

private def fGraph : SimpleGraph FVert where
  Adj := fGraphAdj
  symm := ⟨by
    rintro (a | i | j) (b | k | l) h <;> dsimp only [fGraphAdj] at h ⊢ <;>
      first | exact h | exact Nat.dist_comm _ _ ▸ h⟩
  loopless := ⟨by
    rintro (a | i | j) h <;> dsimp only [fGraphAdj, Nat.dist] at h <;> omega⟩

private lemma walk_fx0_inl (a : Fin 3) : ∃ p : fGraph.Walk fx0 (.inl a), p.length ≤ 2 := by
  have h12 : fGraph.Adj fw1 fx0 := by change Nat.dist 1 2 = 1; decide
  have h01 : fGraph.Adj fv fw1 := by change Nat.dist 0 1 = 1; decide
  fin_cases a
  · exact ⟨.cons h12.symm (.cons h01.symm .nil), Nat.le_refl 2⟩
  · exact ⟨.cons h12.symm .nil, Nat.le_succ 1⟩
  · exact ⟨.nil, Nat.zero_le 2⟩

private lemma walk_fx0_z : ∀ k (hk : k < 17),
    ∃ p : fGraph.Walk fx0 (.inr (.inr ⟨k, hk⟩)), p.length ≤ 10 := by
  intro k hk
  by_cases h9 : k < 9
  · have hy : fGraph.Adj fx0 (.inr (.inl ⟨k, h9⟩)) := rfl
    have hz : fGraph.Adj (.inr (.inl ⟨k, h9⟩)) (.inr (.inr ⟨k, hk⟩)) := rfl
    exact ⟨.cons hy (.cons hz .nil), by exact Nat.le_add_right 2 8⟩
  · have hind : ∀ (d : ℕ) (hd : d ≤ 8),
        ∃ p : fGraph.Walk fx0 (.inr (.inr ⟨8 + d, by omega⟩)), p.length ≤ 2 + d := by
      intro d hd
      induction d with
      | zero =>
        have hy : fGraph.Adj fx0 (.inr (.inl ⟨8, by omega⟩)) := rfl
        have hz : fGraph.Adj (.inr (.inl ⟨8, by omega⟩)) (.inr (.inr ⟨8, by omega⟩)) := rfl
        exact ⟨.cons hy (.cons hz .nil), Nat.le_refl 2⟩
      | succ d ih =>
        obtain ⟨p, hp⟩ := ih (by omega)
        have hadj : fGraph.Adj
            (.inr (.inr ⟨8 + d, by omega⟩)) (.inr (.inr ⟨8 + (d + 1), by omega⟩)) := by
          change Nat.dist (8 + d) (8 + (d + 1)) = 1; unfold Nat.dist; omega
        exact ⟨p.concat hadj, by rw [Walk.length_concat]; omega⟩
    obtain ⟨p, hp⟩ := hind (k - 8) (by omega)
    exact ⟨p.copy rfl (congrArg (fun x ↦ Sum.inr (Sum.inr x)) (Fin.ext (by dsimp only; omega))),
      by rw [Walk.length_copy]; omega⟩

private lemma connected_fGraph : fGraph.Connected := by
  refine (connected_iff_exists_forall_reachable fGraph).mpr ⟨fx0, fun u ↦ ?_⟩
  rcases u with a | i | j
  · exact (walk_fx0_inl a).choose.reachable
  · exact (Walk.cons (rfl : fGraph.Adj fx0 (.inr (.inl i))) .nil).reachable
  · exact (walk_fx0_z j.1 j.2).choose.reachable

private lemma natDist_le_dist_of_adj_lip {φ : FVert → ℕ}
    (hlip : ∀ u v, fGraph.Adj u v → Nat.dist (φ u) (φ v) ≤ 1) (u v : FVert) :
    Nat.dist (φ u) (φ v) ≤ fGraph.dist u v := by
  have hwalk : ∀ {a b : FVert} (q : fGraph.Walk a b), Nat.dist (φ a) (φ b) ≤ q.length := by
    intro a b q
    induction q with
    | nil => simp [Nat.dist]
    | @cons a b c hadj q ih =>
      have h1 := hlip a b hadj
      have htri := Nat.dist.triangle_inequality (φ a) (φ b) (φ c)
      rw [Walk.length_cons]
      omega
  obtain ⟨p, hp⟩ := connected_fGraph.exists_walk_length_eq_dist u v
  exact hp ▸ hwalk p

private def phiV : FVert → ℕ
  | .inl a => a.1
  | .inr (.inl _) => 3
  | .inr (.inr j) => if j.1 ≤ 8 then 4 else j.1 - 4

private lemma phiV_lip : ∀ u v, fGraph.Adj u v → Nat.dist (phiV u) (phiV v) ≤ 1 := by
  intro u v h
  rcases u with a | i | j <;> rcases v with b | k | l <;> dsimp only [fGraph, fGraphAdj] at h
  · dsimp only [phiV]; unfold Nat.dist at h ⊢; lia
  · dsimp only [phiV]; have := a.2; unfold Nat.dist; lia
  · dsimp only [phiV]; have := b.2; unfold Nat.dist; lia
  · dsimp only [phiV]; have := i.2; split_ifs <;> unfold Nat.dist <;> lia
  · dsimp only [phiV]; have := k.2; split_ifs <;> unfold Nat.dist <;> lia
  · dsimp only [phiV]; split_ifs <;> unfold Nat.dist at h ⊢ <;> lia

private def phiZ0 : FVert → ℕ
  | .inl a => 4 - a.1
  | .inr (.inl i) => if i.1 = 0 then 1 else if i.1 = 1 then 2 else 3
  | .inr (.inr j) => if j.1 ≤ 2 then j.1 else if j.1 ≤ 7 then 3 else 4

private lemma phiZ0_lip : ∀ u v, fGraph.Adj u v → Nat.dist (phiZ0 u) (phiZ0 v) ≤ 1 := by
  intro u v h
  rcases u with a | i | j <;> rcases v with b | k | l <;> dsimp only [fGraph, fGraphAdj] at h
  · dsimp only [phiZ0]; have := a.2; have := b.2; unfold Nat.dist at h ⊢; lia
  · dsimp only [phiZ0]; have := a.2; split_ifs <;> unfold Nat.dist <;> lia
  · dsimp only [phiZ0]; have := b.2; split_ifs <;> unfold Nat.dist <;> lia
  · dsimp only [phiZ0]; have := i.2; split_ifs <;> unfold Nat.dist <;> lia
  · dsimp only [phiZ0]; have := k.2; split_ifs <;> unfold Nat.dist <;> lia
  · dsimp only [phiZ0]; split_ifs <;> unfold Nat.dist at h ⊢ <;> lia

private def phiZ16 : FVert → ℕ
  | .inl a => 12 - a.1
  | .inr (.inl _) => 9
  | .inr (.inr j) => if j.1 ≤ 8 then 8 else 16 - j.1

private lemma phiZ16_lip : ∀ u v, fGraph.Adj u v → Nat.dist (phiZ16 u) (phiZ16 v) ≤ 1 := by
  intro u v h
  rcases u with a | i | j <;> rcases v with b | k | l <;> dsimp only [fGraph, fGraphAdj] at h
  · dsimp only [phiZ16]; have := a.2; have := b.2; unfold Nat.dist at h ⊢; lia
  · dsimp only [phiZ16]; have := a.2; unfold Nat.dist; lia
  · dsimp only [phiZ16]; have := b.2; unfold Nat.dist; lia
  · dsimp only [phiZ16]; have := i.2; split_ifs <;> unfold Nat.dist <;> lia
  · dsimp only [phiZ16]; have := k.2; split_ifs <;> unfold Nat.dist <;> lia
  · dsimp only [phiZ16]; have := j.2; have := l.2; split_ifs <;> unfold Nat.dist at h ⊢ <;> lia

private def fRank : FVert → ℕ
  | .inl a => a.1
  | .inr (.inl i) => 3 + 2 * i.1
  | .inr (.inr j) => if j.1 ≤ 8 then 4 + 2 * j.1 else j.1 + 12

private lemma fRank_injective : Function.Injective fRank := by
  rintro (a | i | j) (b | k | l) h <;> dsimp only [fRank] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · omega
  · split_ifs at h <;> omega
  · omega
  · exact congrArg (fun x ↦ Sum.inr (Sum.inl x)) (Fin.ext (by omega))
  · split_ifs at h <;> omega
  · split_ifs at h <;> omega
  · split_ifs at h <;> omega
  · split_ifs at h <;> exact congrArg (fun x ↦ Sum.inr (Sum.inr x)) (Fin.ext (by omega))

private lemma dist_fx0_le_two_of_rank_lt {m' : FVert} (h1 : 2 < fRank m') (h2 : fRank m' < 20) :
    fGraph.dist fx0 m' ≤ 2 := by
  rcases m' with a | i | j <;> dsimp only [fRank] at h1 h2
  · omega
  · have hy : fGraph.Adj fx0 (fy i) := rfl
    exact (dist_le (.cons hy .nil)).trans (Nat.le_succ 1)
  · split_ifs at h2 with hj8
    · have hy : fGraph.Adj fx0 (fy ⟨j.1, by omega⟩) := rfl
      have hz : fGraph.Adj (fy ⟨j.1, by omega⟩) (fz j) := rfl
      exact (dist_le (.cons hy (.cons hz .nil))).trans (Nat.le_refl 2)
    · omega

private lemma fGraph_dist_le_two_of_rank_between {m m' b' : FVert} (hmb : fGraph.dist m b' ≤ 1)
    (h1 : fRank m < fRank m') (h2 : fRank m' < fRank b') : fGraph.dist m m' ≤ 2 := by
  have hne : m ≠ b' := fun h ↦ by subst h; omega
  have hadj : fGraph.Adj m b' := dist_eq_one_iff_adj.mp (by
    have hpos : 0 < fGraph.dist m b' := connected_fGraph.pos_dist_of_ne hne
    omega)
  rcases m with a | i | j <;> rcases b' with b | k | l
  · dsimp only [fGraph, fGraphAdj] at hadj; unfold Nat.dist at hadj
    dsimp only [fRank] at h1 h2; omega
  · dsimp only [fGraph, fGraphAdj] at hadj
    have ha2 : a = ⟨2, by omega⟩ := Fin.ext hadj
    have := k.2
    rw [ha2] at h1 ⊢
    exact dist_fx0_le_two_of_rank_lt
      (by dsimp only [fRank] at h1; exact h1) (by have h2' : fRank m' < 3 + 2 * k.1 := h2; omega)
  · exact hadj.elim
  · dsimp only [fGraph, fGraphAdj] at hadj
    exfalso
    have := i.2; have := b.2; dsimp only [fRank] at h1 h2; lia
  · exact hadj.elim
  · dsimp only [fGraph, fGraphAdj] at hadj; have := i.2; dsimp only [fRank] at h1 h2
    rcases m' with c | m'i | m'j <;> dsimp only [fRank] at h1 h2 <;>
      first | (have := c.2; omega) | (have := m'i.2; omega) | (split_ifs at h1 h2 <;> lia)
  · exact hadj.elim
  · dsimp only [fGraph, fGraphAdj] at hadj; have := k.2
    rcases m' with c | m'i | m'j <;> dsimp only [fRank] at h1 h2 <;>
      first | (have := c.2; omega) | (have := m'i.2; omega) | (split_ifs at h1 h2 <;> lia)
  · dsimp only [fGraph, fGraphAdj] at hadj
    have hj8 : j.1 ≤ 7 := by
      dsimp only [fRank] at h1 h2; split_ifs at h1 h2 <;> unfold Nat.dist at hadj <;> lia
    have hl_eq : l.1 = j.1 + 1 := by
      dsimp only [fRank] at h1 h2; split_ifs at h1 h2 <;> unfold Nat.dist at hadj <;> lia
    rcases m' with c | m'i | m'j <;> dsimp only [fRank] at h1 h2
    · have := c.2; split_ifs at h1 <;> omega
    · have hm'i : m'i.1 = j.1 + 1 := by have := m'i.2; split_ifs at h1 h2 <;> omega
      have hzl : fGraph.Adj (fz j) (fz l) := hadj
      have hly : fGraph.Adj (fz l) (fy m'i) := by change m'i.1 = l.1; omega
      exact (dist_le (.cons hzl (.cons hly .nil))).trans (Nat.le_refl 2)
    · split_ifs at h1 h2 <;> omega

private def fSel (u v : FVert) : FVert :=
  if fRank u ≤ fRank v then u else v

private lemma fSel_comm (u v : FVert) : fSel u v = fSel v u := by
  dsimp only [fSel]
  split_ifs with h1 h2 h2
  · exact fRank_injective (Nat.le_antisymm h1 h2)
  · rfl
  · rfl
  · omega

private lemma fSel_mem (u v : FVert) : fSel u v = u ∨ fSel u v = v := by
  dsimp only [fSel]; split_ifs <;> simp

private lemma fRank_fSel_le (u v : FVert) :
    fRank (fSel u v) ≤ fRank u ∧ fRank (fSel u v) ≤ fRank v := by
  dsimp only [fSel]; split_ifs with h
  · exact ⟨le_rfl, h⟩
  · exact ⟨by omega, le_rfl⟩

private noncomputable def fPairSel (A : pairFamily fGraph.WithGraphDist) : FVert :=
  let h := Set.ncard_eq_two.mp A.2
  fSel h.choose.toVert h.choose_spec.choose.toVert

private lemma fPairSel_eq {A : pairFamily fGraph.WithGraphDist} {x y : FVert}
    (hA : (A.1 : Set fGraph.WithGraphDist) = {.ofVert x, .ofVert y}) :
    fPairSel A = fSel x y := by
  dsimp only [fPairSel]
  generalize_proofs h
  rcases h.choose_spec.choose_spec with ⟨hne, hEq⟩
  have hmem₁ : h.choose ∈ ({.ofVert x, .ofVert y} : Set fGraph.WithGraphDist) :=
    (Set.ext_iff.mp (hA.symm.trans hEq) h.choose).mpr (Set.mem_insert _ _)
  have hmem₂ : h.choose_spec.choose ∈ ({.ofVert x, .ofVert y} : Set fGraph.WithGraphDist) :=
    (Set.ext_iff.mp (hA.symm.trans hEq) h.choose_spec.choose).mpr
      (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem₁ hmem₂
  rcases hmem₁ with h1 | h1 <;> rcases hmem₂ with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · rw [congrArg WithGraphDist.toVert h1, congrArg WithGraphDist.toVert h2]
  · rw [congrArg WithGraphDist.toVert h1, congrArg WithGraphDist.toVert h2, fSel_comm]
  · exact absurd (h1.trans h2.symm) hne

private lemma fPairSel_mem (A : pairFamily fGraph.WithGraphDist) :
    WithGraphDist.ofVert (fPairSel A) ∈ (A.1 : Set fGraph.WithGraphDist) := by
  rcases Set.ncard_eq_two.mp A.2 with ⟨x, y, _, hEq⟩
  rw [fPairSel_eq hEq, hEq, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases fSel_mem x.toVert y.toVert with h | h
  · exact Or.inl (congrArg WithGraphDist.ofVert h)
  · exact Or.inr (congrArg WithGraphDist.ofVert h)

private lemma fGraph_dist_le_twenty (u v : FVert) : fGraph.dist u v ≤ 20 := by
  let _ : Fact fGraph.Connected := ⟨connected_fGraph⟩
  have h1 : fGraph.dist fx0 u ≤ 10 := by
    rcases u with a | i | j
    · exact ((walk_fx0_inl a).choose_spec.trans' (dist_le _)).trans (by omega)
    · have hy : fGraph.Adj fx0 (fy i) := rfl
      exact (dist_le (.cons hy .nil)).trans (by exact Nat.le_add_right 1 9)
    · exact (walk_fx0_z j.1 j.2).choose_spec.trans' (dist_le _)
  have h2 : fGraph.dist fx0 v ≤ 10 := by
    rcases v with a | i | j
    · exact ((walk_fx0_inl a).choose_spec.trans' (dist_le _)).trans (by omega)
    · have hy : fGraph.Adj fx0 (fy i) := rfl
      exact (dist_le (.cons hy .nil)).trans (by exact Nat.le_add_right 1 9)
    · exact (walk_fx0_z j.1 j.2).choose_spec.trans' (dist_le _)
  have htri := connected_fGraph.dist_triangle (u := u) (v := fx0) (w := v)
  rw [fGraph.dist_comm (u := u) (v := fx0)] at htri
  omega

private def fChain (i : ℕ) : FVert :=
  if h : i ≤ 16 then .inr (.inr ⟨i, by omega⟩) else .inr (.inr ⟨16, by omega⟩)

/-- Concrete counterexample showing that Claim 3's literal endpoint-ball radius `p + r` fails when
`p < r`: on the `29`-vertex graph `Fin 3 ⊕ (Fin 9 ⊕ Fin 17)` (`v - w_1 - x_0`, branches
`x_0 - y_i - z_i` for `0 ≤ i ≤ 8`, and chain `z_0 - ... - z_{16}`), the interleaved linear-order
`2`-selector has minimal modulus `r = 2`, yet for `p = 1 < r` (`q = 7`, `p + r = 3`), `v = fv`,
and `z = fChain` (`m = 16`), every hypothesis of Claim 3 holds while the nearest chain index
`j = 8` (`d(v, z_8) = 4`) satisfies `q < j < m - q`. -/
theorem claim3_counterexample_of_lt_modulus :
    ∃ (V : Type) (Γ : SimpleGraph V) (_ : Fact Γ.Connected)
      (f : pairFamily Γ.WithGraphDist → Γ.WithGraphDist)
      (hf : IsSelector (pairFamily Γ.WithGraphDist) f)
      (r p j m : ℕ) (v : V) (z : ℕ → V),
      twoSelectorModulus hf = r ∧
      0 < p ∧
      p < r ∧
      2 * (r + p) + 1 ≤ m ∧
      j ≤ m ∧
      (∀ i < m, Γ.dist (z i) (z (i + 1)) ≤ p) ∧
      (∀ i ≤ m, Γ.dist v (z j) ≤ Γ.dist v (z i)) ∧
      p + r < Γ.dist v (z j) ∧
      (∀ i, (2 * (r + p) + 1) + 1 ≤ i → i ≤ m → z i ∉ Γ.metricBall (z 0) (p + r)) ∧
      (∀ i ≤ m - (2 * (r + p) + 1), z i ∉ Γ.metricBall (z m) (p + r)) ∧
      ¬ (j ≤ 2 * (r + p) + 1 ∨ m - (2 * (r + p) + 1) ≤ j) := by
  let _ : Fact fGraph.Connected := ⟨connected_fGraph⟩
  let f : pairFamily fGraph.WithGraphDist → fGraph.WithGraphDist := fun A ↦ .ofVert (fPairSel A)
  have hf : IsSelector (pairFamily fGraph.WithGraphDist) f := by
    refine ⟨fun W hW ↦ ?_, fPairSel_mem⟩
    rcases isControlled_nonemptySet_iff.mp (isControlled_subtype_iff.mp hW) with ⟨E, hE, _⟩
    rcases isControlled_withGraphDist_iff.mp hE with ⟨mE, _⟩
    refine isControlled_withGraphDist_iff.mpr ⟨mE + 20, ?_⟩
    rintro _ ⟨⟨A, B⟩, _, rfl⟩
    change fGraph.dist (fPairSel A) (fPairSel B) ≤ mE + 20
    exact (fGraph_dist_le_twenty _ _).trans (by omega)
  have hmod2 : ∀ A B : pairFamily fGraph.WithGraphDist,
      Metric.hausdorffEDist (A.1 : Set fGraph.WithGraphDist)
        (B.1 : Set fGraph.WithGraphDist) ≤ 1 →
      fGraph.dist (f A).toVert (f B).toVert ≤ 2 := by
    intro A B hAB
    have hlt : Metric.hausdorffEDist (A.1 : Set fGraph.WithGraphDist)
        (B.1 : Set fGraph.WithGraphDist) < 2 := hAB.trans_lt (by norm_num)
    have hlt' : Metric.hausdorffEDist (B.1 : Set fGraph.WithGraphDist)
        (A.1 : Set fGraph.WithGraphDist) < 2 := by rwa [Metric.hausdorffEDist_comm]
    rcases Set.ncard_eq_two.mp A.2 with ⟨x₁, x₂, _, hA⟩
    rcases Set.ncard_eq_two.mp B.2 with ⟨y₁, y₂, _, hB⟩
    change fGraph.dist (fPairSel A) (fPairSel B) ≤ 2
    rw [fPairSel_eq hA, fPairSel_eq hB]
    have hnearA : ∀ u ∈ (A.1 : Set fGraph.WithGraphDist),
        ∃ b ∈ (B.1 : Set fGraph.WithGraphDist), fGraph.dist u.toVert b.toVert ≤ 1 := fun u hu ↦ by
      obtain ⟨b, hb, hab⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hu hlt
      rw [edist_dist, dist_withGraphDist, realDist_def] at hab
      have h2 : (fGraph.dist u.toVert b.toVert : ℝ) < 2 :=
        (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp (hab.trans_eq (by norm_num))
      exact ⟨b, hb, Nat.lt_succ_iff.mp (by exact_mod_cast h2)⟩
    have hnearB : ∀ w ∈ (B.1 : Set fGraph.WithGraphDist),
        ∃ a ∈ (A.1 : Set fGraph.WithGraphDist), fGraph.dist w.toVert a.toVert ≤ 1 := fun w hw ↦ by
      obtain ⟨a, ha, hba⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hw hlt'
      rw [edist_dist, dist_withGraphDist, realDist_def] at hba
      have h2 : (fGraph.dist w.toVert a.toVert : ℝ) < 2 :=
        (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp (hba.trans_eq (by norm_num))
      exact ⟨a, ha, Nat.lt_succ_iff.mp (by exact_mod_cast h2)⟩
    set mA := fSel x₁.toVert x₂.toVert
    set mB := fSel y₁.toVert y₂.toVert
    have hmA_mem : WithGraphDist.ofVert mA ∈ (A.1 : Set fGraph.WithGraphDist) := by
      rw [hA, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases fSel_mem x₁.toVert x₂.toVert with hm | hm
      · exact Or.inl (congrArg WithGraphDist.ofVert hm)
      · exact Or.inr (congrArg WithGraphDist.ofVert hm)
    have hmB_mem : WithGraphDist.ofVert mB ∈ (B.1 : Set fGraph.WithGraphDist) := by
      rw [hB, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases fSel_mem y₁.toVert y₂.toVert with hm | hm
      · exact Or.inl (congrArg WithGraphDist.ofVert hm)
      · exact Or.inr (congrArg WithGraphDist.ofVert hm)
    have hmA_le : ∀ a ∈ (A.1 : Set fGraph.WithGraphDist), fRank mA ≤ fRank a.toVert := by
      intro a ha
      rw [hA, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with ha | ha <;> rw [ha]
      · exact (fRank_fSel_le x₁.toVert x₂.toVert).1
      · exact (fRank_fSel_le x₁.toVert x₂.toVert).2
    have hmB_le : ∀ b ∈ (B.1 : Set fGraph.WithGraphDist), fRank mB ≤ fRank b.toVert := by
      intro b hb
      rw [hB, Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases hb with hb | hb <;> rw [hb]
      · exact (fRank_fSel_le y₁.toVert y₂.toVert).1
      · exact (fRank_fSel_le y₁.toVert y₂.toVert).2
    rcases lt_trichotomy (fRank mA) (fRank mB) with hltR | heqR | hgtR
    · obtain ⟨b, hb, hdb⟩ := hnearA (.ofVert mA) hmA_mem
      have hmb : fRank mB ≤ fRank b.toVert := hmB_le b hb
      rcases eq_or_lt_of_le hmb with heq | hlt2
      · rw [fRank_injective heq]; exact hdb.trans (by omega)
      · exact fGraph_dist_le_two_of_rank_between hdb hltR hlt2
    · rw [fRank_injective heqR, fGraph.dist_self]; omega
    · obtain ⟨a, ha, hda⟩ := hnearB (.ofVert mB) hmB_mem
      have hma : fRank mA ≤ fRank a.toVert := hmA_le a ha
      rw [fGraph.dist_comm]
      rcases eq_or_lt_of_le hma with heq | hlt2
      · rw [fRank_injective heq]; exact hda.trans (by omega)
      · exact fGraph_dist_le_two_of_rank_between hda hgtR hlt2
  have hfx0_fy1 : fGraph.dist fx0 (fy 1) ≤ 1 :=
    (dist_eq_one_iff_adj.mpr (rfl : fGraph.Adj fx0 (fy 1))).le
  have hfx0_fz0_ne : fx0 ≠ fz 0 := by simp [fx0, fz]
  have hfy1_fz0_ne : fy 1 ≠ fz 0 := by simp [fy, fz]
  let A := twoSelectorPair fGraph hfx0_fz0_ne
  let B := twoSelectorPair fGraph hfy1_fz0_ne
  have hAB : Metric.hausdorffEDist (A.1 : Set fGraph.WithGraphDist)
      (B.1 : Set fGraph.WithGraphDist) ≤ 1 :=
    hausdorffEDist_twoSelectorPair_le_one (Γ := fGraph) hfx0_fz0_ne hfy1_fz0_ne hfx0_fy1
  have hfA : (f A).toVert = fx0 := by
    change fPairSel A = fx0
    rw [fPairSel_eq (coe_twoSelectorPair fGraph hfx0_fz0_ne)]
    simp [fSel, fRank, fx0, fz]
  have hfB : (f B).toVert = fz 0 := by
    change fPairSel B = fz 0
    rw [fPairSel_eq (coe_twoSelectorPair fGraph hfy1_fz0_ne)]
    simp [fSel, fRank, fy, fz]
  have hmod_ge : 2 ≤ twoSelectorModulus hf := by
    have hd := dist_apply_le_twoSelectorModulus hf hAB
    rw [hfA, hfB] at hd
    have hlb := natDist_le_dist_of_adj_lip phiZ0_lip fx0 (fz 0)
    have hval : Nat.dist (phiZ0 fx0) (phiZ0 (fz 0)) = 2 := by simp [phiZ0, fx0, fz, Nat.dist]
    omega
  have hmod_eq : twoSelectorModulus hf = 2 :=
    Nat.le_antisymm ((twoSelectorModulus_le_iff hf).mpr hmod2) hmod_ge
  have hdv8 : fGraph.dist fv (fChain 8) = 4 := by
    have h1 : fGraph.Adj fv fw1 := by change Nat.dist 0 1 = 1; decide
    have h2 : fGraph.Adj fw1 fx0 := by change Nat.dist 1 2 = 1; decide
    have h3 : fGraph.Adj fx0 (fy ⟨8, by omega⟩) := rfl
    have h4 : fGraph.Adj (fy ⟨8, by omega⟩) (fChain 8) := rfl
    have hub : fGraph.dist fv (fChain 8) ≤ 4 :=
      (dist_le (.cons h1 (.cons h2 (.cons h3 (.cons h4 .nil))))).trans (Nat.le_refl 4)
    have hlb := natDist_le_dist_of_adj_lip phiV_lip fv (fChain 8)
    have hval : Nat.dist (phiV fv) (phiV (fChain 8)) = 4 := by decide
    rw [hval] at hlb
    omega
  refine ⟨FVert, fGraph, ⟨connected_fGraph⟩, f, hf, 2, 1, 8, 16, fv, fChain,
    hmod_eq, zero_lt_one, by decide, by decide, by decide,
    ?_, ?_, ?_, ?_, ?_, by decide⟩
  · intro i hi
    have hadj : fGraph.Adj (fChain i) (fChain (i + 1)) := by
      have hi1 : i ≤ 16 := by omega
      have hi2 : i + 1 ≤ 16 := by omega
      dsimp only [fChain]; simp only [hi1, hi2, ↓reduceDIte]
      change Nat.dist i (i + 1) = 1; unfold Nat.dist; omega
    exact (dist_eq_one_iff_adj.mpr hadj).le
  · intro i hi
    have hlb := natDist_le_dist_of_adj_lip phiV_lip fv (fChain i)
    have hval : Nat.dist (phiV fv) (phiV (fChain i)) = if i ≤ 8 then 4 else i - 4 := by
      dsimp only [fv, fChain, phiV]
      simp only [hi, ↓reduceDIte]
      split_ifs <;> unfold Nat.dist <;> omega
    rw [hval] at hlb
    split_ifs at hlb <;> omega
  · omega
  · intro i hi1 hi2
    rw [notMem_metricBall_iff_lt_dist]
    have hlb := natDist_le_dist_of_adj_lip phiZ0_lip (fChain 0) (fChain i)
    have hval : Nat.dist (phiZ0 (fChain 0)) (phiZ0 (fChain i)) =
        if i ≤ 2 then i else if i ≤ 7 then 3 else 4 := by
      have h0 : (0 : ℕ) ≤ 16 := by omega
      dsimp only [fChain, phiZ0]
      simp only [h0, hi2, ↓reduceDIte]
      split_ifs <;> unfold Nat.dist <;> omega
    rw [hval] at hlb
    split_ifs at hlb <;> omega
  · intro i hi
    rw [notMem_metricBall_iff_lt_dist]
    have hi16 : i ≤ 16 := by omega
    have hlb := natDist_le_dist_of_adj_lip phiZ16_lip (fChain 16) (fChain i)
    have hval : Nat.dist (phiZ16 (fChain 16)) (phiZ16 (fChain i)) =
        if i ≤ 8 then 8 else 16 - i := by
      dsimp only [fChain, phiZ16]
      simp only [le_rfl, hi16, ↓reduceDIte]
      split_ifs <;> unfold Nat.dist <;> omega
    rw [hval] at hlb
    split_ifs at hlb <;> omega

end Claim3Counterexample

end Papers.arxiv_2104_10654
