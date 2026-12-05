module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian van Daalen, Inigo Bermejo, Lianne
   Ippel, Andre Dekker, "Privacy preserving n-party scalar product protocol", arXiv:2112.09436,
   https://arxiv.org/abs/2112.09436, DOI: https://doi.org/10.1109/TPDS.2023.3238768. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_09436.Defs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum

/-!
# Scalability, Communication Complexity, and Commodity-Server Allocation

Formalizes the scalability, message-complexity, and commodity-server results of Section 3.2
and Figure 1 of van Daalen, Ippel, Dekker, and Bermejo,
*Privacy Preserving $n$-Party Scalar Product Protocol* (`arXiv:2112.09436`, `main.tex:340–445`).

## Main definitions

* `Papers.arxiv_2112_09436.roundMessages`: number of messages `n + n * (n - 1) + n` exchanged
  in a single $n$-party protocol round (Section 3.2.1, `main.tex:348`).
* `Papers.arxiv_2112_09436.protocolCount`: recursive total number of protocol invocations
  $P(2) = 1$, $P(n) = 1 + \sum_{x=2}^{n-1} \binom{n}{x} P(n - x + 1)$ (Figure 1, `main.tex:365`).
* `Papers.arxiv_2112_09436.messageCount`: recursive total number of messages
  $M(2) = 6$, $M(n) = (n^2 + n) + \sum_{x=2}^{n-1} \binom{n}{x} M(n - x + 1)$ (Figure 1,
  `main.tex:373`).
* `Papers.arxiv_2112_09436.SizeIndexedSubprotocol`: reachable subprotocols under the linear
  $(n - 1)$-commodity-server allocation sharing one server per protocol size (Section 3.2.2,
  `main.tex:436`).
* `Papers.arxiv_2112_09436.AncestorPath`: root-to-node ancestor paths in the recursion tree
  when non-participating parties double as commodity servers without ancestor reuse
  (Section 3.2.2, `main.tex:443`).

## Main results

* `Papers.arxiv_2112_09436.card_leftoverSubsets_of_card`,
  `Papers.arxiv_2112_09436.card_leftoverSubsets_add_eq_two_pow`:
  there are $\binom{n}{x}$ direct subprotocols with $x$ random-matrix factors ($2 \le x < n$),
  totalling $2^n - n - 2$ direct subprotocols (`main.tex:341`).
* `Papers.arxiv_2112_09436.roundMessages_eq`: a single $n$-party round sends $n^2 + n$
  messages (`main.tex:348`).
* `Papers.arxiv_2112_09436.ProtocolRandomness.nodeCount_eq_protocolCount`,
  `Papers.arxiv_2112_09436.ProtocolRandomness.totalMessages_eq_messageCount`:
  exact correspondence between the recursion tree of `ProtocolRandomness` and the recurrences
  `protocolCount` / `messageCount`.
* `Papers.arxiv_2112_09436.protocolCount_figure1`,
  `Papers.arxiv_2112_09436.messageCount_figure1`: exact verification of all 12 data points in
  Figure 1 (`main.tex:365, 373`).
* `Papers.arxiv_2112_09436.factorial_pred_le_protocolCount`,
  `Papers.arxiv_2112_09436.factorial_le_protocolCount`,
  `Papers.arxiv_2112_09436.six_mul_protocolCount_le_messageCount`:
  super-factorial growth lower bounds (`main.tex:341`).
* `Papers.arxiv_2112_09436.linear_commodity_servers_valid`,
  `Papers.arxiv_2112_09436.linear_commodity_servers_depth_witness`:
  $n - 1$ commodity servers suffice across all subprotocols (shared by size) (`main.tex:436`).
* `Papers.arxiv_2112_09436.party_reuse_commodity_server_available`:
  at every subprotocol node along any ancestor path, at least $2$ (hence at least $1$) original
  parties are available to act as commodity server without participating as a data owner or
  repeating an ancestor commodity server (`main.tex:443`).
-/

public section

namespace Papers.arxiv_2112_09436

/-! ### Direct subprotocol counts and single-round message complexity -/

/-- For each $x$, the number of subsets $S \subseteq \mathrm{Fin}\,n$ with $|S| = x$ is
$\binom{n}{x}$ (Section 3.2, `main.tex:341`). -/
theorem card_subsets_of_card (n x : ℕ) :
    (Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = x)).card = n.choose x := by
  have h :
      Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = x) =
        Finset.powersetCard x (Finset.univ : Finset (Fin n)) := by
    ext S
    simp [Finset.mem_powersetCard]
  rw [h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The total number of direct subprotocols of an $n$-party protocol equals
$\sum_{x=2}^{n-1} \binom{n}{x}$ (Section 3.2, `main.tex:341`). -/
theorem card_leftoverSubsets (n : ℕ) :
    (leftoverSubsets n).card = ∑ x ∈ Finset.Ico 2 n, n.choose x := by
  have hmaps : ∀ S ∈ leftoverSubsets n, S.card ∈ Finset.Ico 2 n := by
    intro S hS
    rw [Finset.mem_Ico]
    exact mem_leftoverSubsets_iff.mp hS
  have hfilt_self : (leftoverSubsets n).filter (fun S ↦ S.card ∈ Finset.Ico 2 n) =
      leftoverSubsets n := by
    rw [Finset.filter_eq_self]
    exact hmaps
  rw [← hfilt_self, ← Finset.sum_card_fiberwise_eq_card_filter (s := leftoverSubsets n)
    (t := Finset.Ico 2 n) (g := Finset.card)]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxeq :
      (leftoverSubsets n).filter (fun S ↦ S.card = x) =
        Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = x) := by
    ext S
    simp only [Finset.mem_filter, mem_leftoverSubsets_iff, Finset.mem_univ, true_and]
    rw [Finset.mem_Ico] at hx
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h ▸ hx.1, h ▸ hx.2⟩, h⟩⟩
  rw [hxeq, card_subsets_of_card]

/-- Closed form for the number of direct subprotocols when $n \ge 2$:
`(leftoverSubsets n).card + n + 2 = 2 ^ n`, i.e., $2^n - n - 2$. -/
theorem card_leftoverSubsets_add_eq_two_pow {n : ℕ} (hn : 2 ≤ n) :
    (leftoverSubsets n).card + n + 2 = 2 ^ n := by
  rw [card_leftoverSubsets]
  have hbinom : ∑ x ∈ Finset.range (n + 1), n.choose x = 2 ^ n := Nat.sum_range_choose n
  have hsplit1 :
      Finset.range (n + 1) = insert n (Finset.range n) := Finset.range_add_one
  have hsplit2 :
      Finset.range n = {0, 1} ∪ Finset.Ico 2 n := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_Ico]
    omega
  have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Ico 2 n) := by
    rw [Finset.disjoint_left]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_Ico]
    omega
  rw [hsplit1, Finset.sum_insert Finset.notMem_range_self, hsplit2, Finset.sum_union hdisj,
    Finset.sum_pair (by omega : (0 : ℕ) ≠ 1), Nat.choose_self, Nat.choose_zero_right,
    Nat.choose_one_right] at hbinom
  omega

/-- Number of messages sent in a single $n$-party protocol round (Section 3.2.1, `main.tex:348`):
$n$ shares from the commodity server, $n(n - 1)$ masked-matrix messages between pairs of parties,
and $n$ intermediate-result messages. -/
def roundMessages (n : ℕ) : ℕ :=
  n + n * (n - 1) + n

/-- For every $n \ge 1$, a single $n$-party protocol round sends $n^2 + n$ messages
(Section 3.2.1, `main.tex:348`). -/
theorem roundMessages_eq {n : ℕ} (hn : 1 ≤ n) : roundMessages n = n ^ 2 + n := by
  rw [roundMessages]
  have hsub : n * (n - 1) + n = n ^ 2 := by
    calc
      n * (n - 1) + n = n * (n - 1) + n * 1 := by rw [mul_one]
      _ = n * ((n - 1) + 1) := (Nat.mul_add n (n - 1) 1).symm
      _ = n * n := by rw [Nat.sub_add_cancel hn]
      _ = n ^ 2 := (sq n).symm
  omega

/-! ### Recursive protocol count and message count (Figure 1, `main.tex:348, 364–374`) -/

/-- Total number of protocol invocations in the $n$-party protocol recursion tree:
$P(2) = 1$ and $P(n) = 1 + \sum_{x=2}^{n-1} \binom{n}{x} P(n - x + 1)$ for $n \ge 3$
(Figure 1, `main.tex:365`). -/
def protocolCount (n : ℕ) : ℕ :=
  if n < 2 then 0
  else if n = 2 then 1
  else
    1 + ∑ x ∈ (Finset.Ico 2 n).attach,
      n.choose x.1 * protocolCount (n - x.1 + 1)
termination_by n
decreasing_by
  have hx := Finset.mem_Ico.mp x.2
  omega

/-- Total number of messages sent across the $n$-party protocol recursion tree:
$M(2) = 6$ and $M(n) = (n^2 + n) + \sum_{x=2}^{n-1} \binom{n}{x} M(n - x + 1)$ for $n \ge 3$
(Section 3.2.1, `main.tex:348`; Figure 1, `main.tex:373`). -/
def messageCount (n : ℕ) : ℕ :=
  if n < 2 then 0
  else if n = 2 then 6
  else
    (n ^ 2 + n) + ∑ x ∈ (Finset.Ico 2 n).attach,
      n.choose x.1 * messageCount (n - x.1 + 1)
termination_by n
decreasing_by
  have hx := Finset.mem_Ico.mp x.2
  omega

/-- Base value $P(2) = 1$. -/
theorem protocolCount_two : protocolCount 2 = 1 := by
  rw [protocolCount]
  norm_num

/-- Recurrence for `protocolCount` at $n \ge 3$:
$P(n) = 1 + \sum_{x=2}^{n-1} \binom{n}{x} P(n - x + 1)$. -/
theorem protocolCount_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    protocolCount n = 1 + ∑ x ∈ Finset.Ico 2 n, n.choose x * protocolCount (n - x + 1) := by
  conv_lhs => rw [protocolCount]
  have h1 : ¬ n < 2 := by omega
  have h2 : ¬ n = 2 := by omega
  simp only [h1, h2, ↓reduceIte]
  congr 1
  exact Finset.sum_attach (Finset.Ico 2 n) (fun x ↦ n.choose x * protocolCount (n - x + 1))

/-- Base value $M(2) = 6$. -/
theorem messageCount_two : messageCount 2 = 6 := by
  rw [messageCount]
  norm_num

/-- Recurrence for `messageCount` at $n \ge 3$:
$M(n) = (n^2 + n) + \sum_{x=2}^{n-1} \binom{n}{x} M(n - x + 1)$. -/
theorem messageCount_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    messageCount n =
      (n ^ 2 + n) + ∑ x ∈ Finset.Ico 2 n, n.choose x * messageCount (n - x + 1) := by
  conv_lhs => rw [messageCount]
  have h1 : ¬ n < 2 := by omega
  have h2 : ¬ n = 2 := by omega
  simp only [h1, h2, ↓reduceIte]
  congr 1
  exact Finset.sum_attach (Finset.Ico 2 n) (fun x ↦ n.choose x * messageCount (n - x + 1))

/-- Helper grouping a function depending only on `S.card` over `leftoverSubsets n`. -/
private theorem sum_leftoverSubsets_of_card (n : ℕ) (f : ℕ → ℕ) :
    (∑ S ∈ leftoverSubsets n, f S.card) =
      ∑ x ∈ Finset.Ico 2 n, n.choose x * f x := by
  have hmaps : ∀ S ∈ leftoverSubsets n, S.card ∈ Finset.Ico 2 n := by
    intro S hS
    exact Finset.mem_Ico.mpr (mem_leftoverSubsets_iff.mp hS)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hconst :
      (∑ S ∈ (leftoverSubsets n).filter (fun S ↦ S.card = x), f S.card) =
        ∑ _S ∈ (leftoverSubsets n).filter (fun S ↦ S.card = x), f x :=
    Finset.sum_congr rfl fun S hS ↦ congrArg f (Finset.mem_filter.mp hS).2
  rw [hconst, Finset.sum_const, smul_eq_mul]
  congr 1
  have hxeq :
      (leftoverSubsets n).filter (fun S ↦ S.card = x) =
        Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = x) := by
    ext S
    simp only [Finset.mem_filter, mem_leftoverSubsets_iff, Finset.mem_univ, true_and]
    rw [Finset.mem_Ico] at hx
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h ▸ hx.1, h ▸ hx.2⟩, h⟩⟩
  rw [hxeq, card_subsets_of_card]

/-- Every valid recursive randomness tree `rand : ProtocolRandomness ι R n` executes exactly
`protocolCount n` protocol invocations. -/
theorem ProtocolRandomness.nodeCount_eq_protocolCount {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] :
    ∀ {n : ℕ} (rand : ProtocolRandomness ι R n), rand.nodeCount = protocolCount n
  | 2, .base Ra Rb ra rb v₂ hshare => by
      rw [ProtocolRandomness.nodeCount_base, protocolCount_two]
  | n, .step hn Rvec r v₂ hshare sub => by
      rw [ProtocolRandomness.nodeCount_step, protocolCount_of_three_le hn]
      congr 1
      have hsub :
          (∑ S ∈ (leftoverSubsets n).attach,
              (sub S.1 (mem_leftoverSubsets_iff.mp S.2).1
                (mem_leftoverSubsets_iff.mp S.2).2).nodeCount) =
            ∑ S ∈ (leftoverSubsets n).attach, protocolCount (n - S.1.card + 1) :=
        Finset.sum_congr rfl fun S _ ↦
          ProtocolRandomness.nodeCount_eq_protocolCount _
      rw [hsub, Finset.sum_attach (leftoverSubsets n) (fun S ↦ protocolCount (n - S.card + 1)),
        sum_leftoverSubsets_of_card n (fun x ↦ protocolCount (n - x + 1))]

/-- Every valid recursive randomness tree `rand : ProtocolRandomness ι R n` transmits exactly
`messageCount n` messages across its recursion tree. -/
theorem ProtocolRandomness.totalMessages_eq_messageCount {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] :
    ∀ {n : ℕ} (rand : ProtocolRandomness ι R n), rand.totalMessages = messageCount n
  | 2, .base Ra Rb ra rb v₂ hshare => by
      rw [ProtocolRandomness.totalMessages_base, messageCount_two]
  | n, .step hn Rvec r v₂ hshare sub => by
      rw [ProtocolRandomness.totalMessages_step, messageCount_of_three_le hn]
      congr 1
      have hsub :
          (∑ S ∈ (leftoverSubsets n).attach,
              (sub S.1 (mem_leftoverSubsets_iff.mp S.2).1
                (mem_leftoverSubsets_iff.mp S.2).2).totalMessages) =
            ∑ S ∈ (leftoverSubsets n).attach, messageCount (n - S.1.card + 1) :=
        Finset.sum_congr rfl fun S _ ↦
          ProtocolRandomness.totalMessages_eq_messageCount _
      rw [hsub, Finset.sum_attach (leftoverSubsets n) (fun S ↦ messageCount (n - S.card + 1)),
        sum_leftoverSubsets_of_card n (fun x ↦ messageCount (n - x + 1))]

/-- Exact verification of all protocol counts in Figure 1 (`main.tex:365`):
`(2, 1), (3, 4), (4, 29), (5, 336), (6, 5687), (7, 132294)`. -/
theorem protocolCount_figure1 :
    protocolCount 2 = 1 ∧
      protocolCount 3 = 4 ∧
      protocolCount 4 = 29 ∧
      protocolCount 5 = 336 ∧
      protocolCount 6 = 5687 ∧
      protocolCount 7 = 132294 := by
  have h2 : protocolCount 2 = 1 := protocolCount_two
  have h3 : protocolCount 3 = 4 := by
    rw [protocolCount_of_three_le (by omega)]
    have : Finset.Ico 2 3 = {2} := by decide
    rw [this, Finset.sum_singleton]
    simp only [Nat.reduceSub, Nat.reduceAdd, h2]
    decide
  have h4 : protocolCount 4 = 29 := by
    rw [protocolCount_of_three_le (by omega)]
    have : Finset.Ico 2 4 = {2, 3} := by decide
    rw [this, Finset.sum_pair (by omega)]
    simp only [Nat.reduceSub, Nat.reduceAdd, h3, h2]
    decide
  have h5 : protocolCount 5 = 336 := by
    rw [protocolCount_of_three_le (by omega)]
    have : Finset.Ico 2 5 = {2, 3, 4} := by decide
    rw [this, Finset.sum_insert (by decide), Finset.sum_pair (by omega)]
    simp only [Nat.reduceSub, Nat.reduceAdd, h4, h3, h2]
    decide
  have h6 : protocolCount 6 = 5687 := by
    rw [protocolCount_of_three_le (by omega)]
    have : Finset.Ico 2 6 = {2, 3, 4, 5} := by decide
    rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by omega)]
    simp only [Nat.reduceSub, Nat.reduceAdd, h5, h4, h3, h2]
    decide
  have h7 : protocolCount 7 = 132294 := by
    rw [protocolCount_of_three_le (by omega)]
    have : Finset.Ico 2 7 = {2, 3, 4, 5, 6} := by decide
    rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by omega)]
    simp only [Nat.reduceSub, Nat.reduceAdd, h6, h5, h4, h3, h2]
    decide
  exact ⟨h2, h3, h4, h5, h6, h7⟩

/-- Exact verification of all message counts in Figure 1 (`main.tex:373`):
`(2, 6), (3, 30), (4, 224), (5, 2600), (6, 44008), (7, 1023736)`. -/
theorem messageCount_figure1 :
    messageCount 2 = 6 ∧
      messageCount 3 = 30 ∧
      messageCount 4 = 224 ∧
      messageCount 5 = 2600 ∧
      messageCount 6 = 44008 ∧
      messageCount 7 = 1023736 := by
  have h2 : messageCount 2 = 6 := messageCount_two
  have h3 : messageCount 3 = 30 := by
    rw [messageCount_of_three_le (by omega)]
    have : Finset.Ico 2 3 = {2} := by decide
    rw [this, Finset.sum_singleton]
    simp only [Nat.reduceSub, Nat.reduceAdd, h2]
    decide
  have h4 : messageCount 4 = 224 := by
    rw [messageCount_of_three_le (by omega)]
    have : Finset.Ico 2 4 = {2, 3} := by decide
    rw [this, Finset.sum_pair (by omega)]
    simp only [Nat.reduceSub, Nat.reduceAdd, h3, h2]
    decide
  have h5 : messageCount 5 = 2600 := by
    rw [messageCount_of_three_le (by omega)]
    have : Finset.Ico 2 5 = {2, 3, 4} := by decide
    rw [this, Finset.sum_insert (by decide), Finset.sum_pair (by omega)]
    simp only [Nat.reduceSub, Nat.reduceAdd, h4, h3, h2]
    decide
  have h6 : messageCount 6 = 44008 := by
    rw [messageCount_of_three_le (by omega)]
    have : Finset.Ico 2 6 = {2, 3, 4, 5} := by decide
    rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by omega)]
    simp only [Nat.reduceSub, Nat.reduceAdd, h5, h4, h3, h2]
    decide
  have h7 : messageCount 7 = 1023736 := by
    rw [messageCount_of_three_le (by omega)]
    have : Finset.Ico 2 7 = {2, 3, 4, 5, 6} := by decide
    rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by omega)]
    simp only [Nat.reduceSub, Nat.reduceAdd, h6, h5, h4, h3, h2]
    decide
  exact ⟨h2, h3, h4, h5, h6, h7⟩

/-! ### Factorial and super-factorial growth lower bounds (`main.tex:341`) -/

/-- Step lower bound: for every $n \ge 3$,
$\binom{n}{2} P(n - 1) < P(n)$. -/
theorem choose_two_mul_protocolCount_lt {n : ℕ} (hn : 3 ≤ n) :
    n.choose 2 * protocolCount (n - 1) < protocolCount n := by
  rw [protocolCount_of_three_le hn]
  have hmem : (2 : ℕ) ∈ Finset.Ico 2 n := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hterm :
      n.choose 2 * protocolCount (n - 2 + 1) ≤
        ∑ x ∈ Finset.Ico 2 n, n.choose x * protocolCount (n - x + 1) :=
    Finset.single_le_sum (f := fun x ↦ n.choose x * protocolCount (n - x + 1))
      (fun _ _ ↦ Nat.zero_le _) hmem
  have heq : n - 2 + 1 = n - 1 := by omega
  rw [heq] at hterm
  omega

/-- For every $n \ge 2$, $(n - 1)! \le P(n)$. -/
theorem factorial_pred_le_protocolCount :
    ∀ n : ℕ, 2 ≤ n → (n - 1).factorial ≤ protocolCount n
  | 0, hn => absurd hn (by omega)
  | 1, hn => absurd hn (by omega)
  | 2, _ => by rw [protocolCount_two]; norm_num
  | n + 3, _ => by
      have ih := factorial_pred_le_protocolCount (n + 2) (by omega)
      have hstep := choose_two_mul_protocolCount_lt (n := n + 3) (by omega)
      have hchoose : n + 2 ≤ (n + 3).choose 2 := by
        rw [Nat.choose_two_right]
        have hsub : n + 3 - 1 = n + 2 := by omega
        rw [hsub]
        have hmul : 2 * (n + 2) ≤ (n + 3) * (n + 2) :=
          Nat.mul_le_mul_right (n + 2) (by omega)
        omega
      have hfac : (n + 2).factorial = (n + 2) * (n + 1).factorial := Nat.factorial_succ (n + 1)
      have hle1 : (n + 2) * (n + 1).factorial ≤ (n + 3).choose 2 * protocolCount (n + 2) :=
        Nat.mul_le_mul hchoose ih
      change (n + 2).factorial ≤ protocolCount (n + 3)
      rw [hfac]
      exact le_trans hle1 (le_of_lt hstep)

/-- Factorial growth lower bound (Section 3.2, `main.tex:341`):
for every $n \ge 4$, $n! \le P(n)$. -/
theorem factorial_le_protocolCount :
    ∀ n : ℕ, 4 ≤ n → n.factorial ≤ protocolCount n
  | 0, hn => absurd hn (by omega)
  | 1, hn => absurd hn (by omega)
  | 2, hn => absurd hn (by omega)
  | 3, hn => absurd hn (by omega)
  | 4, _ => by
      rw [protocolCount_figure1.2.2.1]
      norm_num [Nat.factorial]
  | n + 5, _ => by
      have ih := factorial_le_protocolCount (n + 4) (by omega)
      have hstep := choose_two_mul_protocolCount_lt (n := n + 5) (by omega)
      have hchoose : n + 5 ≤ (n + 5).choose 2 := by
        rw [Nat.choose_two_right]
        have hsub : n + 5 - 1 = n + 4 := by omega
        rw [hsub]
        have hmul : 2 * (n + 5) ≤ (n + 5) * (n + 4) := by
          rw [mul_comm 2 (n + 5)]
          exact Nat.mul_le_mul_left (n + 5) (by omega)
        omega
      have hfac : (n + 5).factorial = (n + 5) * (n + 4).factorial := Nat.factorial_succ (n + 4)
      have hle1 : (n + 5) * (n + 4).factorial ≤ (n + 5).choose 2 * protocolCount (n + 4) :=
        Nat.mul_le_mul hchoose ih
      rw [hfac]
      exact le_trans hle1 (le_of_lt hstep)

/-- Every protocol invocation sends at least $6$ messages, so $6 P(n) \le M(n)$ for all $n \ge 2$.
-/
theorem six_mul_protocolCount_le_messageCount (n : ℕ) (hn : 2 ≤ n) :
    6 * protocolCount n ≤ messageCount n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h2 : n = 2
    · subst h2
      rw [protocolCount_two, messageCount_two]
    · have hn3 : 3 ≤ n := by omega
      rw [protocolCount_of_three_le hn3, messageCount_of_three_le hn3, Nat.mul_add, mul_one,
        Finset.mul_sum]
      have h6 : 6 ≤ n ^ 2 + n := by nlinarith
      have hsum :
          (∑ x ∈ Finset.Ico 2 n, 6 * (n.choose x * protocolCount (n - x + 1))) ≤
            ∑ x ∈ Finset.Ico 2 n, n.choose x * messageCount (n - x + 1) := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        rw [Finset.mem_Ico] at hx
        have hrec := ih (n - x + 1) (by omega) (by omega)
        calc
          6 * (n.choose x * protocolCount (n - x + 1)) =
              n.choose x * (6 * protocolCount (n - x + 1)) := by ring
          _ ≤ n.choose x * messageCount (n - x + 1) := Nat.mul_le_mul_left _ hrec
      omega

/-- Corollary: for every $n \ge 4$, the total message count satisfies $6 \cdot n! \le M(n)$. -/
theorem six_mul_factorial_le_messageCount {n : ℕ} (hn : 4 ≤ n) :
    6 * n.factorial ≤ messageCount n :=
  le_trans (Nat.mul_le_mul_left 6 (factorial_le_protocolCount n hn))
    (six_mul_protocolCount_le_messageCount n (by omega))

/-! ### Section 3.2.2: Commodity-server allocation (`main.tex:433–444`) -/

/-- Entities in the linear $(n - 1)$-commodity-server model (Section 3.2.2, `main.tex:436`):
`Sum.inl i` is original data owner `i : Fin n`, and `Sum.inr s` (`s : Fin (n - 1)`) is the
commodity server assigned to all subprotocols of size `s.val + 2`. -/
abbrev LinearEntity (n : ℕ) := Fin n ⊕ Fin (n - 1)

/-- Reachable subprotocols in the $n$-party recursion tree under the linear $(n - 1)$-server
allocation sharing server `Sum.inr ⟨k - 2, _⟩` across all subprotocols of size `k`
(Section 3.2.2, `main.tex:436`). -/
inductive SizeIndexedSubprotocol (n : ℕ) : (k : ℕ) → Finset (LinearEntity n) → Prop where
  | root (hn : 2 ≤ n) :
      SizeIndexedSubprotocol n n (Finset.univ.image Sum.inl)
  | child {k k' : ℕ} {owners nextOrig : Finset (LinearEntity n)}
      (hparent : SizeIndexedSubprotocol n k owners)
      (hk3 : 3 ≤ k) (hkn : k ≤ n) (hk'2 : 2 ≤ k') (hk'lt : k' < k)
      (hsub : nextOrig ⊆ owners) (hcard : nextOrig.card = k' - 1) :
      SizeIndexedSubprotocol n k' (insert (Sum.inr ⟨k - 2, by omega⟩) nextOrig)

/-- Invariant: in every reachable $k$-party subprotocol under the size-indexed $(n - 1)$-server
allocation, every commodity server appearing as a data owner has size index strictly greater
than $k$, and therefore the server `Sum.inr ⟨k - 2, _⟩` assigned to size $k$ is never a data
owner in that subprotocol (Section 3.2.2, `main.tex:436`). -/
theorem linear_commodity_servers_valid {n k : ℕ} {owners : Finset (LinearEntity n)}
    (h : SizeIndexedSubprotocol n k owners) :
    2 ≤ k ∧ k ≤ n ∧
      (∀ s : Fin (n - 1), Sum.inr s ∈ owners → k < s.val + 2) ∧
      ∀ (hk : k - 2 < n - 1), Sum.inr ⟨k - 2, hk⟩ ∉ owners := by
  induction h with
  | root hn =>
    refine ⟨hn, le_rfl, ?_, ?_⟩
    · intro s hs
      simp only [Finset.mem_image, Finset.mem_univ, true_and, reduceCtorEq, exists_false] at hs
    · intro hk hs
      simp only [Finset.mem_image, Finset.mem_univ, true_and, reduceCtorEq, exists_false] at hs
  | @child k k' owners nextOrig _ hk3 hkn hk'2 hk'lt hsub _ ih =>
    have hgt : ∀ s : Fin (n - 1), Sum.inr s ∈ insert (Sum.inr ⟨k - 2, by omega⟩) nextOrig →
        k' < s.val + 2 := by
      intro s hs
      rcases Finset.mem_insert.mp hs with hEq | hMem
      · have hsval : s.val = k - 2 := congrArg Fin.val (Sum.inr.inj hEq)
        omega
      · have := ih.2.2.1 s (hsub hMem)
        omega
    refine ⟨hk'2, by omega, hgt, ?_⟩
    intro hk' hmem
    have hlt := hgt ⟨k' - 2, hk'⟩ hmem
    dsimp only at hlt
    omega

/-- Non-degenerate witness for `SizeIndexedSubprotocol` at $n = 4$:
there exists a reachable $2$-party subprotocol whose data owners are the size-$4$ and size-$3$
commodity servers, confirming that the $3 = 4 - 1$ distinct size-indexed servers are all
inhabited and disjoint from their subprotocol's data owners. -/
theorem linear_commodity_servers_witness :
    let srv4 : LinearEntity 4 := Sum.inr ⟨2, by omega⟩
    let srv3 : LinearEntity 4 := Sum.inr ⟨1, by omega⟩
    let srv2 : LinearEntity 4 := Sum.inr ⟨0, by omega⟩
    SizeIndexedSubprotocol 4 2 {srv3, srv4} ∧ srv2 ∉ ({srv3, srv4} : Finset (LinearEntity 4)) := by
  dsimp only
  have h4 : SizeIndexedSubprotocol 4 4 (Finset.univ.image Sum.inl) :=
    SizeIndexedSubprotocol.root (by omega)
  have hsub3 : ({Sum.inl (0 : Fin 4), Sum.inl (1 : Fin 4)} : Finset (LinearEntity 4)) ⊆
      Finset.univ.image Sum.inl := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hcard3 : ({Sum.inl (0 : Fin 4), Sum.inl (1 : Fin 4)} : Finset (LinearEntity 4)).card = 2 :=
    by decide
  have h3 :
      SizeIndexedSubprotocol 4 3
        (insert (Sum.inr ⟨2, by omega⟩) {Sum.inl (0 : Fin 4), Sum.inl (1 : Fin 4)}) :=
    SizeIndexedSubprotocol.child h4 (by omega) (by omega) (by omega) (by omega) hsub3 hcard3
  have hsub2 : ({Sum.inr ⟨2, by omega⟩} : Finset (LinearEntity 4)) ⊆
      insert (Sum.inr ⟨2, by omega⟩) {Sum.inl (0 : Fin 4), Sum.inl (1 : Fin 4)} := by
    intro x hx
    simp only [Finset.mem_singleton] at hx
    subst hx
    exact Finset.mem_insert_self _ _
  have hcard2 : ({Sum.inr ⟨2, by omega⟩} : Finset (LinearEntity 4)).card = 1 := by simp
  have h2 :
      SizeIndexedSubprotocol 4 2
        (insert (Sum.inr ⟨1, by omega⟩) {Sum.inr ⟨2, by omega⟩}) :=
    SizeIndexedSubprotocol.child h3 (by omega) (by omega) (by omega) (by omega) hsub2 hcard2
  refine ⟨h2, ?_⟩
  exact (linear_commodity_servers_valid h2).2.2.2 (by omega)

/-- Root-to-node ancestor paths in the $n$-party recursion tree when non-participating original
parties (`some p : Option (Fin n)`) double as commodity servers at depths $d \ge 1$ without
reusing any party as commodity server along an ancestor chain (Section 3.2.2, `main.tex:443`).
The root commodity server Merlin is represented by `none : Option (Fin n)`. -/
inductive AncestorPath (n : ℕ) :
    (depth : ℕ) → (size : ℕ) → (owners : Finset (Option (Fin n))) →
    (usedOrigServers : Finset (Fin n)) → Prop where
  | root (hn : 2 ≤ n) :
      AncestorPath n 0 n (Finset.univ.image some) ∅
  | step {d s s' : ℕ} {owners nextOrig : Finset (Option (Fin n))}
      {used : Finset (Fin n)} {srv : Option (Fin n)}
      (hpath : AncestorPath n d s owners used)
      (hs3 : 3 ≤ s) (hs'2 : 2 ≤ s') (hs'lt : s' < s)
      (hsrv : (d = 0 ∧ srv = none) ∨
        (0 < d ∧ ∃ p : Fin n, srv = some p ∧ some p ∉ owners ∧ p ∉ used))
      (hsub : nextOrig ⊆ owners) (hcard : nextOrig.card = s' - 1) :
      AncestorPath n (d + 1) s' (insert srv nextOrig)
        (match srv with
         | none => used
         | some p => insert p used)

/-- Structural cardinality invariants along every `AncestorPath`. -/
private theorem ancestorPath_invariants {n d s : ℕ} {owners : Finset (Option (Fin n))}
    {used : Finset (Fin n)} (h : AncestorPath n d s owners used) :
    2 ≤ s ∧ s + d ≤ n ∧ owners.card = s ∧
      used.card = (if d = 0 then 0 else d - 1) ∧
      (d = 0 → (none : Option (Fin n)) ∉ owners) ∧
      (0 < d → ((none : Option (Fin n)) ∈ owners ∨ ∃ p ∈ used, some p ∈ owners)) := by
  induction h with
  | root hn =>
    refine ⟨hn, by omega, ?_, by simp, ?_, fun hd ↦ absurd hd (by omega)⟩
    · rw [Finset.card_image_of_injective _ (Option.some_injective (Fin n)), Finset.card_univ,
        Fintype.card_fin]
    · intro _ hmem
      simp only [Finset.mem_image, Finset.mem_univ, true_and, reduceCtorEq, exists_false] at hmem
  | @step d s s' owners nextOrig used srv _ hs3 hs'2 hs'lt hsrv hsub hcard ih =>
    rcases ih with ⟨_, hsdn, _, hused, hzero, _⟩
    have hnotin : srv ∉ nextOrig := by
      intro hmem
      have hmemO : srv ∈ owners := hsub hmem
      rcases hsrv with ⟨rfl, rfl⟩ | ⟨_, p, rfl, hnotO, _⟩
      · exact hzero rfl hmemO
      · exact hnotO hmemO
    have howners' : (insert srv nextOrig).card = s' := by
      rw [Finset.card_insert_of_notMem hnotin, hcard]
      omega
    refine ⟨hs'2, by omega, howners', ?_, fun hd ↦ absurd hd (by omega), ?_⟩
    · rcases hsrv with ⟨rfl, rfl⟩ | ⟨hdpos, p, rfl, _, hpnot⟩
      · simp [hused]
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        rw [Finset.card_insert_of_notMem hpnot, hused]
        have hdne : d ≠ 0 := by omega
        simp only [hdne, ↓reduceIte]
        omega
    · intro _
      rcases hsrv with ⟨rfl, rfl⟩ | ⟨_, p, rfl, _, _⟩
      · exact Or.inl (Finset.mem_insert_self none nextOrig)
      · exact Or.inr ⟨p, Finset.mem_insert_self p used, Finset.mem_insert_self (some p) nextOrig⟩

/-- **Party-Reuse Commodity-Server Theorem** (Section 3.2.2, `main.tex:443`):
at every subprotocol node at depth $d \ge 1$ along any valid ancestor path in the $n$-party
recursion tree, at least $2$ (and in particular at least $1$) original parties are neither
data owners in that subprotocol nor previously used as a commodity server in any ancestor
subprotocol, so a fresh original party is always available to serve as commodity server. -/
theorem party_reuse_commodity_server_available {n d s : ℕ}
    {owners : Finset (Option (Fin n))} {used : Finset (Fin n)}
    (h : AncestorPath n d s owners used) (hd : 0 < d) :
    2 ≤ (Finset.univ.filter (fun p : Fin n ↦ some p ∉ owners ∧ p ∉ used)).card ∧
      ∃ p : Fin n, some p ∉ owners ∧ p ∉ used := by
  rcases ancestorPath_invariants h with ⟨hs2, hsdn, howners, hused, _, hoverlap⟩
  have hused' : used.card = d - 1 := by
    have hdne : d ≠ 0 := by omega
    simpa [hdne] using hused
  let origOwners : Finset (Fin n) := Finset.univ.filter (fun p : Fin n ↦ some p ∈ owners)
  have hnew_le : (origOwners \ used).card ≤ s - 1 := by
    rcases hoverlap hd with hnone | ⟨p₀, hp₀u, hp₀o⟩
    · have himg : origOwners.image some ⊆ owners.erase none := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
        exact Finset.mem_erase.mpr ⟨Option.some_ne_none p, (Finset.mem_filter.mp hp).2⟩
      have hcard_orig : origOwners.card ≤ s - 1 := by
        calc
          origOwners.card = (origOwners.image some).card :=
            (Finset.card_image_of_injective origOwners (Option.some_injective (Fin n))).symm
          _ ≤ (owners.erase none).card := Finset.card_le_card himg
          _ = s - 1 := by rw [Finset.card_erase_of_mem hnone, howners]
      exact le_trans (Finset.card_le_card Finset.sdiff_subset) hcard_orig
    · have himg : origOwners.image some ⊆ owners := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
        exact (Finset.mem_filter.mp hp).2
      have hcard_orig : origOwners.card ≤ s := by
        calc
          origOwners.card = (origOwners.image some).card :=
            (Finset.card_image_of_injective origOwners (Option.some_injective (Fin n))).symm
          _ ≤ owners.card := Finset.card_le_card himg
          _ = s := howners
      have hp₀_mem : p₀ ∈ origOwners :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hp₀o⟩
      have hsub : origOwners \ used ⊆ origOwners.erase p₀ := by
        intro p hp
        rcases Finset.mem_sdiff.mp hp with ⟨hpo, hpu⟩
        refine Finset.mem_erase.mpr ⟨?_, hpo⟩
        rintro rfl
        exact hpu hp₀u
      calc
        (origOwners \ used).card ≤ (origOwners.erase p₀).card := Finset.card_le_card hsub
        _ = origOwners.card - 1 := Finset.card_erase_of_mem hp₀_mem
        _ ≤ s - 1 := Nat.sub_le_sub_right hcard_orig 1
  have hforb : (origOwners ∪ used).card ≤ n - 2 := by
    have hunion : origOwners ∪ used = (origOwners \ used) ∪ used := by
      ext p
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
    have hle : (origOwners ∪ used).card ≤ (origOwners \ used).card + used.card := by
      rw [hunion]
      exact Finset.card_union_le _ _
    omega
  have havail_eq :
      Finset.univ.filter (fun p : Fin n ↦ some p ∉ owners ∧ p ∉ used) = (origOwners ∪ used)ᶜ := by
    ext p
    simp [origOwners]
  have hcard_avail :
      2 ≤ (Finset.univ.filter (fun p : Fin n ↦ some p ∉ owners ∧ p ∉ used)).card := by
    rw [havail_eq, Finset.card_compl, Fintype.card_fin]
    omega
  refine ⟨hcard_avail, ?_⟩
  have hne : (Finset.univ.filter (fun p : Fin n ↦ some p ∉ owners ∧ p ∉ used)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨p, hp⟩ := hne
  exact ⟨p, (Finset.mem_filter.mp hp).2⟩

/-- Non-degenerate witness for `party_reuse_commodity_server_available` at $n = 4$ and depth
$d = 2$: party `2` serves the depth-$1$ subprotocol (size $3$), and at the depth-$2$ child
subprotocol (size $2$) parties `1` and `3` are both available without repeating `2` or colliding
with the data owners. -/
theorem party_reuse_commodity_server_witness :
    ∃ (owners : Finset (Option (Fin 4))) (used : Finset (Fin 4)),
      AncestorPath 4 2 2 owners used ∧
        2 ≤ (Finset.univ.filter (fun p : Fin 4 ↦ some p ∉ owners ∧ p ∉ used)).card := by
  have h0 : AncestorPath 4 0 4 (Finset.univ.image some) ∅ := AncestorPath.root (by omega)
  have hsub1 : ({some (0 : Fin 4), some (1 : Fin 4)} : Finset (Option (Fin 4))) ⊆
      Finset.univ.image some := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have h1 :
      AncestorPath 4 1 3 (insert none {some (0 : Fin 4), some (1 : Fin 4)}) ∅ :=
    AncestorPath.step h0 (by omega) (by omega) (by omega) (Or.inl ⟨rfl, rfl⟩) hsub1 (by decide)
  have hsub2 : ({some (0 : Fin 4)} : Finset (Option (Fin 4))) ⊆
      insert none {some (0 : Fin 4), some (1 : Fin 4)} := by
    intro x hx
    simp only [Finset.mem_singleton] at hx
    subst hx
    simp
  have h2 :
      AncestorPath 4 2 2 (insert (some (2 : Fin 4)) {some (0 : Fin 4)}) (insert (2 : Fin 4) ∅) :=
    AncestorPath.step h1 (by omega) (by omega) (by omega)
      (Or.inr ⟨by omega, (2 : Fin 4), rfl, by decide, by decide⟩) hsub2 (by decide)
  exact ⟨_, _, h2, (party_reuse_commodity_server_available h2 (by omega)).1⟩

end Papers.arxiv_2112_09436
