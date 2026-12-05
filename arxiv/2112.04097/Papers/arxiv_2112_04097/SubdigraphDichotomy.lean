module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Bravo, Florencia Cubría, Marcelo
   Fiori, Vilmar Trevisan, "Characterization of digraphs with three complementarity
   eigenvalues", arXiv:2112.04097 (v2), https://arxiv.org/abs/2112.04097, DOI:
   https://doi.org/10.1007/s10801-023-01218-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.ComplementaritySpectrum
public import PaperLib.Combinatorics.Digraph.Copy
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import Papers.arxiv_2112_04097.Preliminaries
public import Papers.arxiv_2112_04097.InftyDigraph
public import Papers.arxiv_2112_04097.ThetaDigraph
public import Papers.arxiv_2112_04097.ThetaSpectrum

import Mathlib.Data.Set.Card

/-!
# Structural Dichotomy: Existence of `∞`- or `θ`-Subdigraphs

Formalization of Proposition 3.1 (Section 3.1) of Diego Bravo, Florencia Cubría, Marcelo Fiori,
and Vilmar Trevisan, *Characterization of digraphs with three complementarity eigenvalues*
(`arXiv:2112.04097v2`).

## Main declarations

- `Papers.arxiv_2112_04097.prop_exists_infty_or_theta`: every strongly connected finite loopless
  digraph on at least two vertices that is not a directed cycle contains either an `∞`-subdigraph
  or a `θ`-subdigraph, and satisfies `1 < D.complSpectrum.ncard`.

## Source correspondence

- `arxiv_Characterization_of_digraphs_with_three_complementarity_eigenvalues.tex`
  (`arXiv:2112.04097v2`, Section 3.1):
  - Proposition 3.1 (`\label{subdigrafosInftyTheta}`): `prop_exists_infty_or_theta`.
-/

public section

namespace Papers.arxiv_2112_04097

open Digraph Finset Function Relation

section SubdigraphDichotomy

variable {V : Type*}

private lemma add_mod_eq_add_mod_imp_eq {n i₀ a b : ℕ} (ha : a < n) (hb : b < n)
    (hi : i₀ < n) (h : (i₀ + a) % n = (i₀ + b) % n) : a = b := by
  rcases lt_trichotomy (i₀ + a) n with h1 | h1 | h1 <;>
    rcases lt_trichotomy (i₀ + b) n with h2 | h2 | h2
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_of_lt h1, h2, Nat.mod_self] at h; omega
  · have hs : i₀ + b - n < n := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hs] at h; omega
  · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt h2] at h; omega
  · omega
  · have hs : i₀ + b - n < n := by omega
    rw [h1, Nat.mod_self, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hs] at h; omega
  · have hs : i₀ + a - n < n := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt h2] at h; omega
  · have hs : i₀ + a - n < n := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hs, h2, Nat.mod_self] at h; omega
  · have has : i₀ + a - n < n := by omega
    have hbs : i₀ + b - n < n := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt has,
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hbs] at h
    omega

private lemma cycle_not0_eq {V : Type*} {n : ℕ} (c : Fin n → V) (hc_inj : Injective c)
    {i₀ : Fin n} {t : ℕ} (ht1 : 0 < t) (ht2 : t < n)
    (heq : c ⟨(i₀.val + t) % n, Nat.mod_lt _ (by omega)⟩ = c i₀) : False := by
  have h1 : (i₀.val + t) % n = (i₀.val + 0) % n := by
    rw [add_zero, Nat.mod_eq_of_lt i₀.isLt]
    exact congrArg Fin.val (hc_inj heq)
  have := add_mod_eq_add_mod_imp_eq ht2 (by omega) i₀.isLt h1
  omega

private lemma cycle_notj_eq {V : Type*} {n : ℕ} (c : Fin n → V) (hc_inj : Injective c)
    {i₀ j₀ : Fin n} {d₁ : ℕ} (hd₁_lt : d₁ < n) (hj₀_mod : (i₀.val + d₁) % n = j₀.val)
    {t : ℕ} (ht1 : t < n) (ht2 : t ≠ d₁)
    (heq : c ⟨(i₀.val + t) % n, Nat.mod_lt _ (by omega)⟩ = c j₀) : False := by
  have h1 : (i₀.val + t) % n = (i₀.val + d₁) % n := by
    rw [hj₀_mod]
    exact congrArg Fin.val (hc_inj heq)
  exact ht2 (add_mod_eq_add_mod_imp_eq ht1 hd₁_lt i₀.isLt h1)

private lemma cycle_step_adj {V : Type*} {D : Digraph V} {n : ℕ} (hn : 2 ≤ n)
    (c : Fin n → V)
    (hc_adj : ∀ i : Fin n, D.Adj (c i) (c ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (i₀ : Fin n) (t : ℕ) :
    D.Adj (c ⟨(i₀.val + t) % n, Nat.mod_lt _ (by omega)⟩)
      (c ⟨(i₀.val + (t + 1)) % n, Nat.mod_lt _ (by omega)⟩) := by
  have h1 := hc_adj ⟨(i₀.val + t) % n, Nat.mod_lt _ (by omega)⟩
  have hnext : (⟨((i₀.val + t) % n + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
      ⟨(i₀.val + (t + 1)) % n, Nat.mod_lt _ (by omega)⟩ :=
    Fin.ext (by simp only [Nat.mod_add_mod, add_assoc])
  rwa [hnext] at h1

private lemma copy_infty_of_closed_path_same_endpoint {V : Type*} {D : Digraph V} {n : ℕ}
    (hn : 2 ≤ n) (c : Fin n → V) (hc_inj : Injective c)
    (hc_adj : ∀ i : Fin n, D.Adj (c i) (c ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (i₀ : Fin n) (p : List V) (hp_ne : p ≠ []) (hp_nd : p.Nodup) (hp_chain : p.IsChain D.Adj)
    (hp_disj : ∀ v ∈ p, v ∉ Set.range c)
    (hp_head : D.Adj (c i₀) (p.head hp_ne)) (hp_last : D.Adj (p.getLast hp_ne) (c i₀)) :
    (inftyDigraph n (p.length + 1)).ContainsCopy D := by
  let s : ℕ := p.length + 1
  have hs : 2 ≤ s := by
    have : 0 < p.length := List.length_pos_iff.mpr hp_ne
    omega
  let f : Fin (n + s - 1) → V := fun k ↦
    if hk : k.val < n then c ⟨(i₀.val + k.val) % n, Nat.mod_lt _ (by omega)⟩
    else p[k.val - n]'(by have := k.isLt; omega)
  have hfinj : Injective f := by
    intro a b hab
    dsimp [f] at hab
    split_ifs at hab with ha hb hb
    · have ha' : (i₀.val + a.val) % n = (i₀.val + b.val) % n :=
        congrArg Fin.val (hc_inj hab)
      exact Fin.ext (add_mod_eq_add_mod_imp_eq ha hb i₀.isLt ha')
    · exact False.elim (hp_disj _ (List.getElem_mem _) ⟨_, hab⟩)
    · exact False.elim (hp_disj _ (List.getElem_mem _) ⟨_, hab.symm⟩)
    · have hidx : (⟨a.val - n, by have := a.isLt; omega⟩ : Fin p.length) =
          ⟨b.val - n, by have := b.isLt; omega⟩ := (List.nodup_iff_injective_getElem.mp hp_nd) hab
      have hveq := congrArg Fin.val hidx
      dsimp at hveq
      exact Fin.ext (by omega)
  refine ⟨⟨⟨f, fun {u v} huv ↦ ?_⟩, hfinj⟩⟩
  rw [inftyDigraph_adj] at huv
  dsimp [f]
  rcases huv with ((⟨h1, h2⟩ | ⟨_, h1, h2⟩) | (⟨h1, _, h2⟩ | ⟨h1, h2, h3⟩ | ⟨_, h1, h2⟩))
  · have hlt_u : u.val < n := by omega
    have hlt_v : v.val < n := by omega
    simp only [hlt_u, hlt_v, ↓reduceDIte]
    have hnext : (⟨(i₀.val + v.val) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
        ⟨(((i₀.val + u.val) % n) + 1) % n, Nat.mod_lt _ (by omega)⟩ :=
      Fin.ext (by simp only [Nat.mod_add_mod, h2, add_assoc])
    rw [hnext]
    exact hc_adj _
  · have hlt_u : u.val < n := by omega
    have hlt_v : v.val < n := by omega
    simp only [hlt_u, hlt_v, ↓reduceDIte]
    have hnext : (⟨(i₀.val + v.val) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
        ⟨(((i₀.val + u.val) % n) + 1) % n, Nat.mod_lt _ (by omega)⟩ :=
      Fin.ext (by simp only [Nat.mod_add_mod, h1, h2, add_zero,
        show i₀.val + (n - 1) + 1 = i₀.val + n by omega, Nat.add_mod_right])
    rw [hnext]
    exact hc_adj _
  · have hlt_u : u.val < n := by omega
    have hn_v : ¬ v.val < n := by omega
    simp only [hlt_u, hn_v, ↓reduceDIte]
    have hi0 : (⟨(i₀.val + u.val) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i₀ :=
      Fin.ext (by simp [h1, Nat.mod_eq_of_lt i₀.isLt])
    have hphead : p[v.val - n]'(by have := v.isLt; omega) = p.head hp_ne := by
      rw [List.head_eq_getElem_zero]; congr 1; omega
    rw [hi0, hphead]
    exact hp_head
  · have hn_u : ¬ u.val < n := by omega
    have hn_v : ¬ v.val < n := by omega
    simp only [hn_u, hn_v, ↓reduceDIte]
    have hidx : (v.val - n) = (u.val - n) + 1 := by omega
    have hpchain := (List.isChain_iff_getElem.mp hp_chain) (u.val - n) (by have := v.isLt; omega)
    simpa [hidx] using hpchain
  · have hn_u : ¬ u.val < n := by omega
    have hlt_v : v.val < n := by omega
    simp only [hn_u, hlt_v, ↓reduceDIte]
    have hi0 : (⟨(i₀.val + v.val) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i₀ :=
      Fin.ext (by simp [h2, Nat.mod_eq_of_lt i₀.isLt])
    have hplast : p[u.val - n]'(by have := u.isLt; omega) = p.getLast hp_ne := by
      rw [List.getLast_eq_getElem]; congr 1; omega
    rw [hplast, hi0]
    exact hp_last

private lemma copy_theta_case_le {V : Type*} {D : Digraph V} {n : ℕ} (hn : 2 ≤ n)
    (c : Fin n → V) (hc_inj : Injective c)
    (hc_adj : ∀ i : Fin n, D.Adj (c i) (c ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (i₀ j₀ : Fin n) (hij : i₀ ≠ j₀) (p : List V)
    (hp_nd : p.Nodup) (hp_chain : p.IsChain D.Adj)
    (hp_disj : ∀ v ∈ p, v ∉ Set.range c)
    (hp_edge : (p = [] → D.Adj (c i₀) (c j₀)) ∧
      (∀ hp : p ≠ [], D.Adj (c i₀) (p.head hp) ∧ D.Adj (p.getLast hp) (c j₀)))
    {d₁ : ℕ} (hd₁_pos : 0 < d₁) (hd₁_lt : d₁ < n) (hj₀_mod : (i₀.val + d₁) % n = j₀.val)
    (hmx : p.length ≤ d₁ - 1) (hb : 0 < d₁ - 1) :
    HasThetaSubdigraph D := by
  have hn_pos : 0 < n := by omega
  let m : ℕ := p.length
  let x : ℕ := d₁ - 1
  let y : ℕ := n - d₁ - 1
  have hxy_n : x + y + 2 = n := by omega
  have hd₁_eq : x + 1 = d₁ := by omega
  have hc_step := cycle_step_adj hn c hc_adj i₀
  have hi₀_step0 : c i₀ = c ⟨(i₀.val + 0) % n, Nat.mod_lt _ hn_pos⟩ :=
    congrArg c (Fin.ext (by simp [Nat.mod_eq_of_lt i₀.isLt]))
  have hi₀_stepN : c i₀ = c ⟨(i₀.val + n) % n, Nat.mod_lt _ hn_pos⟩ :=
    congrArg c (Fin.ext (by simp [Nat.mod_eq_of_lt i₀.isLt]))
  have hj₀_step : c j₀ = c ⟨(i₀.val + d₁) % n, Nat.mod_lt _ hn_pos⟩ :=
    congrArg c (Fin.ext hj₀_mod.symm)
  let f : Fin (m + x + y + 2) → V := fun k ↦
    if hk0 : k.val = 0 then c i₀
    else if hk1 : k.val ≤ m then p[k.val - 1]'(by omega)
    else if hk2 : k.val ≤ m + x then c ⟨(i₀.val + (k.val - m)) % n, Nat.mod_lt _ hn_pos⟩
    else if hk3 : k.val = m + x + 1 then c j₀
    else c ⟨(i₀.val + (k.val - m)) % n, Nat.mod_lt _ hn_pos⟩
  have hf0 : ∀ (k : Fin (m + x + y + 2)), k.val = 0 → f k = c i₀ := fun k hk ↦ by
    dsimp [f]; split_ifs; rfl
  have hfp : ∀ (k : Fin (m + x + y + 2)) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ m),
      f k = p[k.val - 1]'(by omega) := fun k hk1 hk2 ↦ by
    dsimp [f]; split_ifs <;> first | rfl | omega
  have hfb : ∀ (k : Fin (m + x + y + 2)), m < k.val → k.val ≤ m + x →
      f k = c ⟨(i₀.val + (k.val - m)) % n, Nat.mod_lt _ hn_pos⟩ := fun k hk1 hk2 ↦ by
    dsimp [f]; split_ifs <;> first | rfl | omega
  have hfv : ∀ (k : Fin (m + x + y + 2)), k.val = m + x + 1 → f k = c j₀ := fun k hk ↦ by
    dsimp [f]; split_ifs <;> first | rfl | omega
  have hfc : ∀ (k : Fin (m + x + y + 2)), m + x + 1 < k.val →
      f k = c ⟨(i₀.val + (k.val - m)) % n, Nat.mod_lt _ hn_pos⟩ := fun k hk ↦ by
    dsimp [f]; split_ifs <;> first | rfl | omega
  rw [hasThetaSubdigraph_def]
  refine ⟨m, x, y, hmx, hb, ⟨⟨⟨f, fun {u v} huv ↦ ?_⟩, ?_⟩⟩⟩
  · have hu : u.val < m + x + y + 2 := u.isLt
    have hv : v.val < m + x + y + 2 := v.isLt
    rw [thetaDigraph_adj] at huv
    rcases huv with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, _, h2⟩ | ⟨h1, h2, h3⟩ | ⟨_, h1, h2⟩) |
        (⟨h1, h2, h3⟩ | ⟨h1, h2⟩))
    · have hp_ne : p ≠ [] := List.ne_nil_of_length_pos (by omega)
      rw [hfp v (by omega) (by omega)]
      by_cases hu0 : u.val = 0
      · rw [hf0 u hu0]
        have hp0 : p[v.val - 1]'(by omega) = p.head hp_ne := by
          rw [List.head_eq_getElem_zero]; congr 1; omega
        rw [hp0]
        exact (hp_edge.2 hp_ne).1
      · rw [hfp u (by omega) (by omega)]
        have hpch := (List.isChain_iff_getElem.mp hp_chain) (u.val - 1) (by omega)
        have hidx : (u.val - 1) + 1 = v.val - 1 := by omega
        simpa [hidx] using hpch
    · rw [hfv v h2]
      by_cases hm0 : m = 0
      · rw [hf0 u (by omega)]
        exact hp_edge.1 (List.length_eq_zero_iff.mp hm0)
      · have hp_ne : p ≠ [] := List.ne_nil_of_length_pos (by omega)
        rw [hfp u (by omega) (by omega)]
        have hplast : p[u.val - 1]'(by omega) = p.getLast hp_ne := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        rw [hplast]
        exact (hp_edge.2 hp_ne).2
    · rw [hf0 u h1, hfb v (by omega) (by omega), hi₀_step0]
      convert hc_step 0 using 2
      apply Fin.ext; dsimp; congr 1; omega
    · rw [hfb u (by omega) (by omega), hfb v (by omega) (by omega)]
      convert hc_step (u.val - m) using 2
      apply Fin.ext; dsimp; congr 1; omega
    · rw [hfb u (by omega) (by omega), hfv v h2, hj₀_step]
      convert hc_step x using 2 <;> (apply Fin.ext; dsimp; congr 1; omega)
    · rw [hfc v (by omega)]
      by_cases huv1 : u.val = m + x + 1
      · rw [hfv u huv1, hj₀_step]
        convert hc_step d₁ using 2
        apply Fin.ext; dsimp; congr 1; omega
      · rw [hfc u (by omega)]
        convert hc_step (u.val - m) using 2
        apply Fin.ext; dsimp; congr 1; omega
    · rw [hf0 v h2, hi₀_stepN]
      by_cases hy0 : y = 0
      · rw [hfv u (by omega), hj₀_step]
        convert hc_step (n - 1) using 2 <;> (apply Fin.ext; dsimp; congr 1; omega)
      · rw [hfc u (by omega)]
        convert hc_step (n - 1) using 2 <;> (apply Fin.ext; dsimp; congr 1; omega)
  · intro a b hab
    have ha : a.val < m + x + y + 2 := a.isLt
    have hb_lt : b.val < m + x + y + 2 := b.isLt
    dsimp [f] at hab
    split_ifs at hab with ha0 hb0 ha1 hb1 hb2 hb3 hb1 hb2 hb3
        ha1 hb0 hb1 hb2 hb3 ha2 hb0 hb1 hb2 hb3 ha3 hb0 hb1 hb2 hb3
    all_goals first
      | exact Fin.ext (by omega)
      | exact False.elim (hij (hc_inj hab))
      | exact False.elim (hij (hc_inj hab.symm))
      | exact False.elim (hp_disj _ (List.getElem_mem _) ⟨_, hab⟩)
      | exact False.elim (hp_disj _ (List.getElem_mem _) ⟨_, hab.symm⟩)
      | exact False.elim (cycle_not0_eq c hc_inj (by omega) (by omega) hab)
      | exact False.elim (cycle_not0_eq c hc_inj (by omega) (by omega) hab.symm)
      | exact False.elim (cycle_notj_eq c hc_inj hd₁_lt hj₀_mod (by omega) (by omega) hab)
      | exact False.elim (cycle_notj_eq c hc_inj hd₁_lt hj₀_mod (by omega) (by omega) hab.symm)
      | (have hidx : (⟨a.val - 1, by omega⟩ : Fin p.length) = ⟨b.val - 1, by omega⟩ :=
            (List.nodup_iff_injective_getElem.mp hp_nd) hab
         have hveq := congrArg Fin.val hidx
         dsimp at hveq
         exact Fin.ext (by omega))
      | (have h1 := congrArg Fin.val (hc_inj hab)
         dsimp at h1
         have h2 := add_mod_eq_add_mod_imp_eq (n := n) (by omega) (by omega) i₀.isLt h1
         exact Fin.ext (by omega))

private lemma copy_theta_case_gt {V : Type*} {D : Digraph V} {n : ℕ} (hn : 2 ≤ n)
    (c : Fin n → V) (hc_inj : Injective c)
    (hc_adj : ∀ i : Fin n, D.Adj (c i) (c ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (i₀ j₀ : Fin n) (hij : i₀ ≠ j₀) (p : List V)
    (hp_nd : p.Nodup) (hp_chain : p.IsChain D.Adj)
    (hp_disj : ∀ v ∈ p, v ∉ Set.range c)
    (hp_edge : (p = [] → D.Adj (c i₀) (c j₀)) ∧
      (∀ hp : p ≠ [], D.Adj (c i₀) (p.head hp) ∧ D.Adj (p.getLast hp) (c j₀)))
    {d₁ : ℕ} (hd₁_pos : 0 < d₁) (hd₁_lt : d₁ < n) (hj₀_mod : (i₀.val + d₁) % n = j₀.val)
    (hxm : d₁ - 1 ≤ p.length) (hb : 0 < p.length) :
    HasThetaSubdigraph D := by
  have hn_pos : 0 < n := by omega
  let m : ℕ := p.length
  let x : ℕ := d₁ - 1
  let y : ℕ := n - d₁ - 1
  have hxy_n : x + y + 2 = n := by omega
  have hd₁_eq : x + 1 = d₁ := by omega
  have hp_ne : p ≠ [] := List.ne_nil_of_length_pos hb
  have hc_step := cycle_step_adj hn c hc_adj i₀
  have hi₀_step0 : c i₀ = c ⟨(i₀.val + 0) % n, Nat.mod_lt _ hn_pos⟩ :=
    congrArg c (Fin.ext (by simp [Nat.mod_eq_of_lt i₀.isLt]))
  have hi₀_stepN : c i₀ = c ⟨(i₀.val + n) % n, Nat.mod_lt _ hn_pos⟩ :=
    congrArg c (Fin.ext (by simp [Nat.mod_eq_of_lt i₀.isLt]))
  have hj₀_step : c j₀ = c ⟨(i₀.val + d₁) % n, Nat.mod_lt _ hn_pos⟩ :=
    congrArg c (Fin.ext hj₀_mod.symm)
  let f : Fin (x + m + y + 2) → V := fun k ↦
    if hk0 : k.val = 0 then c i₀
    else if hk1 : k.val ≤ x then c ⟨(i₀.val + k.val) % n, Nat.mod_lt _ hn_pos⟩
    else if hk2 : k.val ≤ x + m then p[k.val - (x + 1)]'(by omega)
    else if hk3 : k.val = x + m + 1 then c j₀
    else c ⟨(i₀.val + (k.val - m)) % n, Nat.mod_lt _ hn_pos⟩
  have hf0 : ∀ (k : Fin (x + m + y + 2)), k.val = 0 → f k = c i₀ := fun k hk ↦ by
    dsimp [f]; split_ifs; rfl
  have hfa : ∀ (k : Fin (x + m + y + 2)) (hk0 : k.val ≠ 0) (hk1 : k.val ≤ x),
      f k = c ⟨(i₀.val + k.val) % n, Nat.mod_lt _ hn_pos⟩ := fun k hk0 hk1 ↦ by
    dsimp [f]; split_ifs <;> first | rfl | omega
  have hfp : ∀ (k : Fin (x + m + y + 2)) (hk1 : x < k.val) (hk2 : k.val ≤ x + m),
      f k = p[k.val - (x + 1)]'(by omega) := fun k hk1 hk2 ↦ by
    dsimp [f]; split_ifs <;> first | rfl | omega
  have hfv : ∀ (k : Fin (x + m + y + 2)), k.val = x + m + 1 → f k = c j₀ := fun k hk ↦ by
    dsimp [f]; split_ifs <;> first | rfl | omega
  have hfc : ∀ (k : Fin (x + m + y + 2)), x + m + 1 < k.val →
      f k = c ⟨(i₀.val + (k.val - m)) % n, Nat.mod_lt _ hn_pos⟩ := fun k hk ↦ by
    dsimp [f]; split_ifs <;> first | rfl | omega
  rw [hasThetaSubdigraph_def]
  refine ⟨x, m, y, hxm, hb, ⟨⟨⟨f, fun {u v} huv ↦ ?_⟩, ?_⟩⟩⟩
  · have hu : u.val < x + m + y + 2 := u.isLt
    have hv : v.val < x + m + y + 2 := v.isLt
    rw [thetaDigraph_adj] at huv
    rcases huv with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, _, h2⟩ | ⟨h1, h2, h3⟩ | ⟨_, h1, h2⟩) |
        (⟨h1, h2, h3⟩ | ⟨h1, h2⟩))
    · by_cases hu0 : u.val = 0
      · rw [hf0 u hu0, hfa v (by omega) (by omega), hi₀_step0]
        convert hc_step 0 using 2
        apply Fin.ext; dsimp; congr 1; omega
      · rw [hfa u hu0 (by omega), hfa v (by omega) (by omega)]
        convert hc_step u.val using 2
        apply Fin.ext; dsimp; congr 1; omega
    · rw [hfv v h2, hj₀_step]
      by_cases hx0 : x = 0
      · rw [hf0 u (by omega), hi₀_step0]
        convert hc_step 0 using 2
        apply Fin.ext; dsimp; congr 1; omega
      · rw [hfa u (by omega) (by omega)]
        convert hc_step u.val using 2
        apply Fin.ext; dsimp; congr 1; omega
    · rw [hf0 u h1, hfp v (by omega) (by omega)]
      have hp0 : p[v.val - (x + 1)]'(by omega) = p.head hp_ne := by
        rw [List.head_eq_getElem_zero]; congr 1; omega
      rw [hp0]
      exact (hp_edge.2 hp_ne).1
    · rw [hfp u (by omega) (by omega), hfp v (by omega) (by omega)]
      have hpch := (List.isChain_iff_getElem.mp hp_chain) (u.val - (x + 1)) (by omega)
      have hidx : u.val - (x + 1) + 1 = v.val - (x + 1) := by omega
      simpa [hidx] using hpch
    · rw [hfp u (by omega) (by omega), hfv v h2]
      have hplast : p[u.val - (x + 1)]'(by omega) = p.getLast hp_ne := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      rw [hplast]
      exact (hp_edge.2 hp_ne).2
    · rw [hfc v (by omega)]
      by_cases huv1 : u.val = x + m + 1
      · rw [hfv u huv1, hj₀_step]
        convert hc_step d₁ using 2
        apply Fin.ext; dsimp; congr 1; omega
      · rw [hfc u (by omega)]
        convert hc_step (u.val - m) using 2
        apply Fin.ext; dsimp; congr 1; omega
    · rw [hf0 v h2, hi₀_stepN]
      by_cases hy0 : y = 0
      · rw [hfv u (by omega), hj₀_step]
        convert hc_step (n - 1) using 2 <;> (apply Fin.ext; dsimp; congr 1; omega)
      · rw [hfc u (by omega)]
        convert hc_step (n - 1) using 2 <;> (apply Fin.ext; dsimp; congr 1; omega)
  · intro a b hab
    have ha : a.val < x + m + y + 2 := a.isLt
    have hb_lt : b.val < x + m + y + 2 := b.isLt
    dsimp [f] at hab
    split_ifs at hab with ha0 hb0 ha1 hb1 hb2 hb3 hb1 hb2 hb3
        ha1 hb0 hb1 hb2 hb3 ha2 hb0 hb1 hb2 hb3 ha3 hb0 hb1 hb2 hb3
    all_goals first
      | exact Fin.ext (by omega)
      | exact False.elim (hij (hc_inj hab))
      | exact False.elim (hij (hc_inj hab.symm))
      | exact False.elim (hp_disj _ (List.getElem_mem _) ⟨_, hab⟩)
      | exact False.elim (hp_disj _ (List.getElem_mem _) ⟨_, hab.symm⟩)
      | exact False.elim (cycle_not0_eq c hc_inj (by omega) (by omega) hab)
      | exact False.elim (cycle_not0_eq c hc_inj (by omega) (by omega) hab.symm)
      | exact False.elim (cycle_notj_eq c hc_inj hd₁_lt hj₀_mod (by omega) (by omega) hab)
      | exact False.elim (cycle_notj_eq c hc_inj hd₁_lt hj₀_mod (by omega) (by omega) hab.symm)
      | (have hidx : (⟨a.val - (x + 1), by omega⟩ : Fin p.length) =
            ⟨b.val - (x + 1), by omega⟩ := (List.nodup_iff_injective_getElem.mp hp_nd) hab
         have hveq := congrArg Fin.val hidx
         dsimp at hveq
         exact Fin.ext (by omega))
      | (have h1 := congrArg Fin.val (hc_inj hab)
         dsimp at h1
         have h2 := add_mod_eq_add_mod_imp_eq (n := n) (by omega) (by omega) i₀.isLt h1
         exact Fin.ext (by omega))

private lemma copy_theta_of_path_diff_endpoints {V : Type*} {D : Digraph V} {n : ℕ} (hn : 2 ≤ n)
    (c : Fin n → V) (hc_inj : Injective c)
    (hc_adj : ∀ i : Fin n, D.Adj (c i) (c ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (i₀ j₀ : Fin n) (hij : i₀ ≠ j₀) (p : List V)
    (hp_nd : p.Nodup) (hp_chain : p.IsChain D.Adj)
    (hp_disj : ∀ v ∈ p, v ∉ Set.range c)
    (hnondeg : p = [] → (i₀.val + 1) % n ≠ j₀.val)
    (hp_edge : (p = [] → D.Adj (c i₀) (c j₀)) ∧
      (∀ hp : p ≠ [], D.Adj (c i₀) (p.head hp) ∧ D.Adj (p.getLast hp) (c j₀))) :
    HasThetaSubdigraph D := by
  let d₁ : ℕ := (j₀.val + n - i₀.val) % n
  have hd₁_pos : 0 < d₁ := by
    dsimp [d₁]
    by_contra h0
    have hdvd : n ∣ j₀.val + n - i₀.val := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hdvd with ⟨q, hq⟩
    have hi0 := i₀.isLt
    have hj0 := j₀.isLt
    have hq_lt : q < 2 := Nat.lt_of_mul_lt_mul_left (a := n) (by omega)
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
    · omega
    · exact hij (Fin.ext (by omega))
  have hd₁_lt : d₁ < n := Nat.mod_lt _ (by omega)
  have hj₀_mod : (i₀.val + d₁) % n = j₀.val := by
    dsimp [d₁]
    have hi0 := i₀.isLt
    have hj0 := j₀.isLt
    rw [Nat.add_mod_mod, show i₀.val + (j₀.val + n - i₀.val) = j₀.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj0]
  have hxm_pos : 0 < d₁ - 1 ∨ 0 < p.length := by
    by_cases hp0 : p = []
    · left
      have hne1 := hnondeg hp0
      have hd1_ne1 : d₁ ≠ 1 := fun h1 ↦ hne1 (by simpa [h1] using hj₀_mod)
      omega
    · right
      exact List.length_pos_iff.mpr hp0
  by_cases hmx : p.length ≤ d₁ - 1
  · exact copy_theta_case_le hn c hc_inj hc_adj i₀ j₀ hij p hp_nd hp_chain hp_disj hp_edge
      hd₁_pos hd₁_lt hj₀_mod hmx (by omega)
  · exact copy_theta_case_gt hn c hc_inj hc_adj i₀ j₀ hij p hp_nd hp_chain hp_disj hp_edge
      hd₁_pos hd₁_lt hj₀_mod (by omega) (by omega)

private lemma exists_list_path_avoiding_set_from_reach {V : Type*} {D : Digraph V} {S : Set V}
    {a b : V} (hab : ReflTransGen D.Adj a b) (ha : a ∉ S) (hb : b ∈ S) :
    ∃ (p : List V) (hp : p ≠ []) (y : V),
      p.Nodup ∧ p.IsChain D.Adj ∧ p.head hp = a ∧ (∀ x ∈ p, x ∉ S) ∧
      y ∈ S ∧ D.Adj (p.getLast hp) y := by
  classical
  have hex_len : ∃ k : ℕ, ∃ (p : List V) (hp : p ≠ []) (y : V),
      p.length = k ∧ p.IsChain D.Adj ∧ p.head hp = a ∧ (∀ x ∈ p, x ∉ S) ∧
      y ∈ S ∧ D.Adj (p.getLast hp) y := by
    have haux : ∀ u : V, ReflTransGen D.Adj u b → u ∉ S →
        ∃ k : ℕ, ∃ (p : List V) (hp : p ≠ []) (y : V),
          p.length = k ∧ p.IsChain D.Adj ∧ p.head hp = u ∧ (∀ x ∈ p, x ∉ S) ∧
          y ∈ S ∧ D.Adj (p.getLast hp) y := by
      intro u hub
      induction hub using Relation.ReflTransGen.head_induction_on with
      | refl => intro hu; exact absurd hb hu
      | @head x v hxv _ ih =>
        intro hx
        by_cases hv : v ∈ S
        · exact ⟨1, [x], by simp, v, rfl, List.isChain_singleton _, rfl,
            by simpa using hx, hv, hxv⟩
        · obtain ⟨k, p, hp, y, hlen, hp_ch, hp_head, hp_not, hyS, hlast⟩ := ih hv
          refine ⟨k + 1, x :: p, by simp, y, by simp [hlen], ?_, rfl, ?_, hyS, ?_⟩
          · rw [List.isChain_cons]
            exact ⟨fun z hz ↦ by
              rw [List.head?_eq_some_head hp, Option.mem_some_iff] at hz
              rw [← hz, hp_head]; exact hxv, hp_ch⟩
          · intro w hw
            rcases List.mem_cons.mp hw with rfl | hwp
            · exact hx
            · exact hp_not w hwp
          · simpa [List.getLast_cons hp] using hlast
    exact haux a hab ha
  obtain ⟨p, hp, y, hlen, hp_ch, hp_head, hp_not, hyS, hlast⟩ := Nat.find_spec hex_len
  have hp_nd : p.Nodup := by
    by_contra hnot
    have hninj : ¬ Injective (fun idx : Fin p.length ↦ p[idx.val]) := fun hinj ↦
      hnot (List.nodup_iff_injective_getElem.mpr hinj)
    rw [not_injective_iff] at hninj
    obtain ⟨i, j, heq, hne⟩ := hninj
    wlog hlt : i.val < j.val generalizing i j
    · exact this j i heq.symm hne.symm (by have := Fin.ext_iff.not.mp hne; omega)
    let q : List V := p.take i.val ++ p.drop j.val
    have hdrop_ne : p.drop j.val ≠ [] := by
      intro hnil
      have hlen0 : (p.drop j.val).length = 0 := by simp [hnil]
      rw [List.length_drop] at hlen0
      have hjlt := j.isLt
      omega
    have hq_ne : q ≠ [] := by simp [q, hdrop_ne]
    have hq_len : q.length < p.length := by
      have hi_le : i.val ≤ p.length := i.isLt.le
      simp only [q, List.length_append, List.length_take, List.length_drop,
        Nat.min_eq_left hi_le]
      have hjlt := j.isLt
      omega
    have hq_sub : ∀ x ∈ q, x ∉ S := fun x hx ↦ by
      rcases List.mem_append.mp hx with h1 | h2
      · exact hp_not x (List.mem_of_mem_take h1)
      · exact hp_not x (List.mem_of_mem_drop h2)
    have hq_head : q.head hq_ne = a := by
      by_cases hi0 : i.val = 0
      · have htake0 : p.take i.val = [] := by simp [hi0]
        simp only [q, htake0, List.nil_append]
        rw [List.head_drop]
        have h0lt : (0 : ℕ) < p.length := List.length_pos_iff.mpr hp
        have hi_eq : p[i.val] = p[0] := by congr 1
        have ha_eq : p[0] = a := by rw [← List.head_eq_getElem_zero hp]; exact hp_head
        exact heq.symm.trans (hi_eq.trans ha_eq)
      · have htake_ne : p.take i.val ≠ [] := by
          intro hnil
          have hlen0 : (p.take i.val).length = 0 := by simp [hnil]
          rw [List.length_take] at hlen0
          have hlenp := List.length_pos_iff.mpr hp
          omega
        rw [List.head_append_left htake_ne, List.head_take, hp_head]
    have hq_last : q.getLast hq_ne = p.getLast hp := by
      rw [List.getLast_append_right hdrop_ne, List.getLast_drop hdrop_ne]
    have hq_ch : q.IsChain D.Adj := by
      rw [List.isChain_append]
      refine ⟨hp_ch.take i.val, hp_ch.drop j.val, fun x hx y' hy' ↦ ?_⟩
      by_cases hi0 : i.val = 0
      · simp [hi0] at hx
      · have htake_ne : p.take i.val ≠ [] := by
          intro hnil
          have hlen0 : (p.take i.val).length = 0 := by simp [hnil]
          rw [List.length_take] at hlen0
          have hlenp := List.length_pos_iff.mpr hp
          omega
        have hx_eq : x = p[i.val - 1]'(by have := i.isLt; omega) := by
          have hx' : (p.take i.val).getLast htake_ne = x := by
            simpa [List.getLast?_eq_some_getLast htake_ne] using hx
          rw [← hx', List.getLast_eq_getElem]
          have hlen_t : (p.take i.val).length = i.val := List.length_take_of_le i.isLt.le
          simp only [hlen_t, List.getElem_take]
        have hy_eq : y' = p[j.val] := by
          have hy'' : (p.drop j.val).head hdrop_ne = y' := by
            simpa [List.head?_eq_some_head hdrop_ne] using hy'
          rw [← hy'', List.head_drop]
        rw [hx_eq, hy_eq, ← heq]
        have hstep := (List.isChain_iff_getElem.mp hp_ch) (i.val - 1) (by have := i.isLt; omega)
        have hidx : i.val - 1 + 1 = i.val := by omega
        simpa [hidx] using hstep
    exact Nat.find_min hex_len (hlen ▸ hq_len)
      ⟨q, hq_ne, y, rfl, hq_ch, hq_head, hq_sub, hyS, hq_last ▸ hlast⟩
  exact ⟨p, hp, y, hp_nd, hp_ch, hp_head, hp_not, hyS, hlast⟩

/-- Every strongly connected finite loopless digraph on at least two vertices that is not a
directed cycle contains either an `∞`-subdigraph or a `θ`-subdigraph, and satisfies
`1 < D.complSpectrum.ncard`. -/
theorem prop_exists_infty_or_theta [Fintype V] [Nontrivial V] {D : Digraph V}
    (hL : D.IsLoopless) (hD : D.IsStronglyConnected) (hnotC : ¬ D.IsCycleDigraph) :
    (HasInftySubdigraph D ∨ HasThetaSubdigraph D) ∧ 1 < D.complSpectrum.ncard := by
  classical
  have hnot_acyc : ¬ D.IsAcyclic := fun hacyc ↦ by
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    exact huv (hacyc.eq_of_reflTransGen (hD u v) (hD v u))
  have hncard_gt1 : 1 < D.complSpectrum.ncard := by
    by_contra hle
    have h0mem : (0 : ℝ) ∈ D.complSpectrum := zero_mem_complSpectrum_of_isLoopless hL
    have h1mem : (1 : ℝ) ∈ D.complSpectrum := one_mem_complSpectrum_of_not_isAcyclic hL hnot_acyc
    have hsub : ({0, 1} : Set ℝ) ⊆ D.complSpectrum := by
      rintro r (rfl | rfl) <;> assumption
    have h2 : 2 ≤ D.complSpectrum.ncard := by
      have hcard : ({0, 1} : Set ℝ).ncard = 2 := Set.ncard_pair zero_ne_one
      rw [← hcard]
      exact Set.ncard_le_ncard hsub D.complSpectrum_finite
    omega
  refine ⟨?_, hncard_gt1⟩
  obtain ⟨S, n, hn, ⟨φ⟩⟩ := hL.exists_induce_iso_directedCycle_of_not_isAcyclic hnot_acyc
  let c : Fin n → V := fun i ↦ (φ.symm i).1
  have hc_inj : Injective c := fun i j hij ↦ φ.symm.injective (Subtype.ext hij)
  have hc_adj : ∀ i : Fin n, D.Adj (c i) (c ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    have h1 : (directedCycle n).Adj i ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ :=
      (directedCycle_adj i _).mpr rfl
    exact induce_adj.mp (φ.symm.map_rel_iff.mpr h1)
  by_cases hSU : S = Set.univ
  · have hex_arc : ∃ i₀ j₀ : Fin n, D.Adj (c i₀) (c j₀) ∧
        (i₀.val + 1) % n ≠ j₀.val := by
      by_contra hno
      push Not at hno
      apply hnotC
      refine ⟨n, hn, ⟨⟨⟨fun v ↦ φ ⟨v, hSU ▸ Set.mem_univ v⟩,
        fun i ↦ c i, fun v ↦ ?_, fun i ↦ ?_⟩, ?_⟩⟩⟩
      · change (φ.symm (φ ⟨v, _⟩)).1 = v
        simp [φ.symm_apply_apply]
      · simp [c, φ.apply_symm_apply]
      · intro u v
        let iu := φ ⟨u, hSU ▸ Set.mem_univ u⟩
        let iv := φ ⟨v, hSU ▸ Set.mem_univ v⟩
        have hu_eq : u = c iu := by simp [c, iu, φ.symm_apply_apply]
        have hv_eq : v = c iv := by simp [c, iv, φ.symm_apply_apply]
        rw [directedCycle_adj]
        constructor
        · intro hmod
          have h1 : (directedCycle n).Adj iu iv := (directedCycle_adj iu iv).mpr hmod
          have h2 : (D.induce S).Adj (φ.symm iu) (φ.symm iv) := φ.symm.map_rel_iff.mpr h1
          simpa [c, iu, iv] using induce_adj.mp h2
        · intro hadj
          exact hno iu iv (hu_eq ▸ hv_eq ▸ hadj)
    obtain ⟨i₀, j₀, hadj, hnot_next⟩ := hex_arc
    have hij : i₀ ≠ j₀ := fun h ↦ hL (c i₀) (h ▸ hadj)
    right
    exact copy_theta_of_path_diff_endpoints hn c hc_inj hc_adj i₀ j₀ hij []
      List.nodup_nil List.isChain_nil (fun _ h ↦ by simp at h) (fun _ ↦ hnot_next)
      ⟨fun _ ↦ hadj, fun h ↦ absurd rfl h⟩
  · have hex_out : ∃ v : V, v ∉ S := by
      by_contra hno
      push Not at hno
      exact hSU (Set.eq_univ_iff_forall.mpr hno)
    obtain ⟨v₀, hv₀S⟩ := hex_out
    have hc_range : Set.range c = S := by
      ext v
      constructor
      · rintro ⟨i, rfl⟩; exact (φ.symm i).2
      · intro hv; exact ⟨φ ⟨v, hv⟩, by simp [c, φ.symm_apply_apply]⟩
    have hex_leave : ∃ i₀ : Fin n, ∃ u : V, u ∉ S ∧ D.Adj (c i₀) u := by
      have hreach0 : ReflTransGen D.Adj (c ⟨0, by omega⟩) v₀ := hD _ _
      have hstep : ∀ {a b : V}, ReflTransGen D.Adj a b → a ∈ S → b ∉ S →
          ∃ s ∈ S, ∃ u ∉ S, D.Adj s u := by
        intro a b hab
        induction hab with
        | refl => intro ha hb; exact absurd ha hb
        | @tail p q _ hpq ih =>
          intro ha hq
          by_cases hp : p ∈ S
          · exact ⟨p, hp, q, hq, hpq⟩
          · exact ih ha hp
      obtain ⟨s, hsS, u, huS, hadj⟩ := hstep hreach0 (φ.symm ⟨0, by omega⟩).2 hv₀S
      rw [← hc_range] at hsS
      obtain ⟨i₀, rfl⟩ := hsS
      exact ⟨i₀, u, huS, hadj⟩
    obtain ⟨i₀, u, huS, hci₀u⟩ := hex_leave
    obtain ⟨p, hp_ne, y, hp_nd, hp_ch, hp_head, hp_not, hyS, hplast⟩ :=
      exists_list_path_avoiding_set_from_reach (hD u (c ⟨0, by omega⟩)) huS
        (φ.symm ⟨0, by omega⟩).2
    rw [← hc_range] at hyS
    obtain ⟨j₀, rfl⟩ := hyS
    have hp_disj : ∀ z ∈ p, z ∉ Set.range c := fun z hz ↦ by
      rw [hc_range]; exact hp_not z hz
    rcases eq_or_ne i₀ j₀ with rfl | hij
    · left
      rw [hasInftySubdigraph_def]
      exact ⟨n, p.length + 1, hn, by have := List.length_pos_iff.mpr hp_ne; omega,
        copy_infty_of_closed_path_same_endpoint hn c hc_inj hc_adj i₀ p hp_ne hp_nd hp_ch
          hp_disj (hp_head ▸ hci₀u) hplast⟩
    · right
      exact copy_theta_of_path_diff_endpoints hn c hc_inj hc_adj i₀ j₀ hij p hp_nd hp_ch
        hp_disj (fun h ↦ absurd h hp_ne)
        ⟨fun h ↦ absurd h hp_ne, fun hp ↦ ⟨hp_head ▸ hci₀u, hplast⟩⟩

end SubdigraphDichotomy

end Papers.arxiv_2112_04097
