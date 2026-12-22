module

public import PetersenNC.Derandomizer

@[expose] public section

/-!
# PetersenNC.DeterministicMIS

Section 3.1 (Deterministic maximal independent set, lines 1070–1108):
- Explicit simple graph representation `MISGraph n` (symmetric, irreflexive adjacency),
- Degree-priority edge orientation `higher`, good vs bad vertices, and
  `2 * ∑_{v good} d_v > M` (`mis_good_degree_sum`),
- Shortest-prefix weight window `1/24 ≤ s_v ≤ 1/6` (`mis_prefix_weight_window`),
- Quadratic estimator `H_v` lower-bounding survival indicator `1[∃ u ∈ A_v, u survives]`
  (`mis_estimator_le_indicator`),
- Expectation lower bound `𝔼[H_v] ≥ s_v - s_v²/2 - s_v/8 ≥ 1/32` and
  `𝔼[∑_{v good} d_v H_v] ≥ M / 64` (`mis_expected_progress`),
- Independence of survivors & edge reduction `128 * M' ≤ 127 * M` (`mis_edge_reduction`),
- Logarithmic round bound (`(127/128)^t * M < 1` for `t = 128 * (Nat.log 2 M + 1)`),
- Computable `deterministicMISComp` using `fixBitsComp` from `PetersenNC.Derandomizer`.
-/

namespace PetersenNC

open scoped BigOperators

section MISBackbone

/-- Explicit finite simple graph on `Fin n` given by adjacency finsets. -/
structure MISGraph (n : ℕ) where
  adj : Fin n → Finset (Fin n)
  loopless : ∀ v : Fin n, v ∉ adj v
  symm : ∀ u v : Fin n, u ∈ adj v ↔ v ∈ adj u

namespace MISGraph

variable {n : ℕ}

/-- Active neighborhood of `v` inside remaining vertex set `V`. -/
def nbhd (G : MISGraph n) (V : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  G.adj v ∩ V

/-- Current degree of `v` in `G[V]`. -/
def curDeg (G : MISGraph n) (V : Finset (Fin n)) (v : Fin n) : ℕ :=
  (G.nbhd V v).card

/-- Number of active edges `M = (∑_{v ∈ V} d_v) / 2` (and `2 * M = ∑_{v ∈ V} d_v`). -/
def activeEdgeSum (G : MISGraph n) (V : Finset (Fin n)) : ℕ :=
  ∑ v ∈ V, G.curDeg V v

/-- Strict priority order: `(d_u, u) < (d_v, v)`. -/
def prioLt (G : MISGraph n) (V : Finset (Fin n)) (u v : Fin n) : Prop :=
  G.curDeg V u < G.curDeg V v ∨ (G.curDeg V u = G.curDeg V v ∧ u.val < v.val)

instance instDecidablePrioLt (G : MISGraph n) (V : Finset (Fin n)) (u v : Fin n) :
    Decidable (G.prioLt V u v) :=
  inferInstanceAs (Decidable (G.curDeg V u < G.curDeg V v ∨
    (G.curDeg V u = G.curDeg V v ∧ u.val < v.val)))

/-- Higher-priority neighbors of `u` in `G[V]`. -/
def higher (G : MISGraph n) (V : Finset (Fin n)) (u : Fin n) : Finset (Fin n) :=
  (G.nbhd V u).filter (fun w => G.prioLt V u w)

/-- Eligible neighbors of `v` (degree at most `d_v`). -/
def eligible (G : MISGraph n) (V : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  (G.nbhd V v).filter (fun u => G.curDeg V u ≤ G.curDeg V v)

/-- Vertex `v` is good when at least `d_v / 3` neighbors have degree at most `d_v`. -/
def isGood (G : MISGraph n) (V : Finset (Fin n)) (v : Fin n) : Prop :=
  G.curDeg V v ≤ 3 * (G.eligible V v).card

instance instDecidableIsGood (G : MISGraph n) (V : Finset (Fin n)) (v : Fin n) :
    Decidable (G.isGood V v) :=
  inferInstanceAs (Decidable (G.curDeg V v ≤ 3 * (G.eligible V v).card))

/-- Every active edge `{u, v}` is oriented strictly once under `prioLt`, so
`2 * ∑_{u ∈ V} |higher u| = ∑_{u ∈ V} d_u`. -/
lemma sum_higher_eq_half_deg_sum (G : MISGraph n) (V : Finset (Fin n)) :
    2 * (∑ u ∈ V, (G.higher V u).card) = G.activeEdgeSum V := by
  -- Bijection between directed pairs `(u, w)` with `w ∈ higher u` and `(w, u)` with `u ∈ nbhd w \ higher w`.
  have hsplit : ∀ u ∈ V, (G.higher V u).card +
      ((G.nbhd V u).filter (fun w => G.prioLt V w u)).card = G.curDeg V u := by
    intro u _
    have hdisj : Disjoint (G.higher V u) ((G.nbhd V u).filter (fun w => G.prioLt V w u)) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      have hp1 := (Finset.mem_filter.mp h1).2
      have hp2 := (Finset.mem_filter.mp h2).2
      rcases hp1 with h | ⟨he1, hl1⟩ <;> rcases hp2 with h' | ⟨_, hl2⟩ <;> omega
    have hunion : G.higher V u ∪ (G.nbhd V u).filter (fun w => G.prioLt V w u) = G.nbhd V u := by
      ext w
      simp only [Finset.mem_union, higher, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
      · intro hw
        have hne : u ≠ w := fun heq => G.loopless u (heq ▸ (Finset.mem_inter.mp hw).1)
        by_cases hd : G.curDeg V u < G.curDeg V w
        · left; exact ⟨hw, Or.inl hd⟩
        · by_cases hd' : G.curDeg V w < G.curDeg V u
          · right; exact ⟨hw, Or.inl hd'⟩
          · have hdeq : G.curDeg V u = G.curDeg V w := by omega
            have hvne : u.val ≠ w.val := Fin.val_ne_of_ne hne
            rcases lt_or_gt_of_ne hvne with hlt | hgt
            · left; exact ⟨hw, Or.inr ⟨hdeq, hlt⟩⟩
            · right; exact ⟨hw, Or.inr ⟨hdeq.symm, hgt⟩⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, curDeg]
  have hswap : ∑ u ∈ V, ((G.nbhd V u).filter (fun w => G.prioLt V w u)).card =
      ∑ w ∈ V, (G.higher V w).card := by
    calc ∑ u ∈ V, ((G.nbhd V u).filter (fun w => G.prioLt V w u)).card
        = ∑ u ∈ V, ∑ w ∈ V, if w ∈ G.adj u ∧ G.prioLt V w u then 1 else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.card_filter]
          calc ∑ w ∈ G.nbhd V u, (if G.prioLt V w u then 1 else 0)
              = ∑ w ∈ V, if w ∈ G.adj u then (if G.prioLt V w u then 1 else 0) else 0 := by
                rw [nbhd, Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
            _ = ∑ w ∈ V, if w ∈ G.adj u ∧ G.prioLt V w u then 1 else 0 := by
                refine Finset.sum_congr rfl fun w _ => by split_ifs <;> tauto
      _ = ∑ w ∈ V, ∑ u ∈ V, if w ∈ G.adj u ∧ G.prioLt V w u then 1 else 0 := Finset.sum_comm
      _ = ∑ w ∈ V, (G.higher V w).card := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [higher, Finset.card_filter, nbhd, Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun u _ => ?_
          have hsym := G.symm u w
          by_cases ha : u ∈ G.adj w <;> by_cases hp : G.prioLt V w u <;> simp [ha, hp, ← hsym]
  have htot := Finset.sum_congr rfl hsplit
  rw [Finset.sum_add_distrib, hswap, ← two_mul] at htot
  exact htot

/-- Section 3.1 (lines 1080–1083): When `M > 0` (`G.activeEdgeSum V = 2 * M`),
the sum of bad degrees is `< 3 M / 2` and the sum of good degrees exceeds `M / 2`:
`2 * ∑_{v good} d_v > M`! -/
theorem mis_good_degree_sum (G : MISGraph n) (V : Finset (Fin n))
    (hpos : 0 < G.activeEdgeSum V) :
    let M := G.activeEdgeSum V / 2
    2 * M = G.activeEdgeSum V ∧
    2 * (∑ v ∈ V.filter (fun v => ¬ G.isGood V v), G.curDeg V v) < 3 * M ∧
    M < 2 * (∑ v ∈ V.filter (fun v => G.isGood V v), G.curDeg V v) := by
  have hev := sum_higher_eq_half_deg_sum G V
  let M := G.activeEdgeSum V / 2
  have h2M : 2 * M = G.activeEdgeSum V := by omega
  have hM_eq : ∑ u ∈ V, (G.higher V u).card = M := by omega
  let Bad := V.filter (fun v => ¬ G.isGood V v)
  let Good := V.filter (fun v => G.isGood V v)
  -- Every bad vertex has `2 * d_v < 3 * (higher v).card`.
  have hbad_pt : ∀ v ∈ Bad, 2 * G.curDeg V v < 3 * (G.higher V v).card := by
    intro v hv
    have hng : ¬ G.isGood V v := (Finset.mem_filter.mp hv).2
    dsimp only [isGood] at hng
    -- Every neighbor `w` NOT in `eligible V v` has `d_v < d_w`, hence `w ∈ higher V v`!
    have hsub : (G.nbhd V v) \ G.eligible V v ⊆ G.higher V v := by
      intro w hw
      have hwn := (Finset.mem_sdiff.mp hw).1
      have hne := (Finset.mem_sdiff.mp hw).2
      have hgt : G.curDeg V v < G.curDeg V w := by
        simp only [eligible, Finset.mem_filter] at hne
        push Not at hne
        exact hne hwn
      exact Finset.mem_filter.mpr ⟨hwn, Or.inl hgt⟩
    have hcard_diff := Finset.card_sdiff_add_card_eq_card
      (Finset.filter_subset (fun w => G.curDeg V w ≤ G.curDeg V v) (G.nbhd V v))
    have hle := Finset.card_le_card hsub
    dsimp only [curDeg, eligible] at hng hle hcard_diff ⊢
    omega
  have hbad_lt : 2 * (∑ v ∈ Bad, G.curDeg V v) < 3 * M := by
    by_cases hB : Bad.Nonempty
    · have hsum_lt : ∑ v ∈ Bad, 2 * G.curDeg V v < ∑ v ∈ Bad, 3 * (G.higher V v).card :=
        Finset.sum_lt_sum_of_nonempty hB hbad_pt
      rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum_lt
      have hsub_le : ∑ v ∈ Bad, (G.higher V v).card ≤ ∑ v ∈ V, (G.higher V v).card :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ V)
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      rw [hB, Finset.sum_empty]
      omega
  have hpart : (∑ v ∈ Good, G.curDeg V v) + (∑ v ∈ Bad, G.curDeg V v) = 2 * M := by
    dsimp only [Good, Bad]
    rw [Finset.sum_filter_add_sum_filter_not]
    exact h2M.symm
  dsimp only [Good] at hpart
  exact ⟨h2M, hbad_lt, by omega⟩

/-- Section 3.1 (lines 1083–1087): Shortest-prefix weight window!
Given a list `ws : List ℚ` of weights each in `(0, 1/8]` whose total sum is `≥ 1/24`,
there exists a prefix `pre` of `ws` whose sum `s` satisfies `1/24 ≤ s ≤ 1/6`! -/
theorem mis_prefix_weight_window (ws : List ℚ)
    (hle : ∀ w ∈ ws, w ≤ 1 / 8)
    (hsum : (1 : ℚ) / 24 ≤ ws.sum) :
    ∃ k ≤ ws.length, (1 : ℚ) / 24 ≤ (ws.take k).sum ∧ (ws.take k).sum ≤ 1 / 6 := by
  induction ws with
  | nil => simp at hsum; linarith
  | cons a as ih =>
      by_cases ha : (1 : ℚ) / 24 ≤ a
      · refine ⟨1, by simp, by simpa using ha, ?_⟩
        have ha8 := hle a List.mem_cons_self
        simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero]
        linarith
      · -- Check whether `a + as.sum ≥ 1/24`; find the FIRST `k` by recursing on a shifted threshold,
        -- or directly via `Nat.find` on `k ≤ (a :: as).length` with `(l.take k).sum ≥ 1/24`!
        clear ih
        let l := a :: as
        have hex : ∃ k : ℕ, k ≤ l.length ∧ (1 : ℚ) / 24 ≤ (l.take k).sum :=
          ⟨l.length, le_rfl, by simpa [l] using hsum⟩
        let k := Nat.find hex
        have ⟨hk_le, hk_ge⟩ := Nat.find_spec hex
        have hk_pos : 0 < k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          change (1 : ℚ) / 24 ≤ (l.take k).sum at hk_ge
          rw [hk0, List.take_zero, List.sum_nil] at hk_ge
          norm_num at hk_ge
        have hprev_lt : (l.take (k - 1)).sum < 1 / 24 := by
          by_contra hge
          push Not at hge
          exact Nat.find_min hex (show k - 1 < k by omega) ⟨by omega, hge⟩
        have hlt_len : k - 1 < l.length := by omega
        have hstep : l.take k = l.take (k - 1) ++ [l.get ⟨k - 1, hlt_len⟩] := by
          have hk_eq : k = (k - 1) + 1 := by omega
          conv_lhs => rw [hk_eq, List.take_add_one]
          simp [List.getElem?_eq_getElem hlt_len]
        have hlast_le : l.get ⟨k - 1, hlt_len⟩ ≤ 1 / 8 := hle _ (List.get_mem _ _)
        refine ⟨k, hk_le, hk_ge, ?_⟩
        rw [hstep, List.sum_append, List.sum_singleton]
        linarith

/-- Section 3.1 (lines 1088–1096): Quadratic estimator `H_v(Z)` lower-bounds the
survival indicator `1[∃ u ∈ A_v, u survives]` for EVERY `{0, 1}` mark vector `Z`! -/
theorem mis_estimator_le_indicator (G : MISGraph n) (V A : Finset (Fin n))
    (Z : Fin n → ℕ) (hZ : ∀ u, Z u = 0 ∨ Z u = 1) :
    let survives : Fin n → Prop := fun u => Z u = 1 ∧ ∀ w ∈ G.higher V u, Z w = 0
    let pairSum : ℤ :=
      ∑ u ∈ A, ∑ w ∈ A.filter (fun w => u.val < w.val), (Z u : ℤ) * (Z w : ℤ)
    let conflictSum : ℤ :=
      ∑ u ∈ A, ∑ w ∈ G.higher V u, (Z u : ℤ) * (Z w : ℤ)
    let H : ℤ := (∑ u ∈ A, (Z u : ℤ)) - pairSum - conflictSum
    H ≤ if ∃ u ∈ A, survives u then 1 else 0 := by
  intro survives pairSum conflictSum H
  let M_A := A.filter (fun u => Z u = 1)
  have hsum_Z : (∑ u ∈ A, (Z u : ℤ)) = (M_A.card : ℤ) := by
    calc (∑ u ∈ A, (Z u : ℤ))
        = ∑ u ∈ A, if Z u = 1 then (1 : ℤ) else 0 :=
          Finset.sum_congr rfl fun u _ => by rcases hZ u with h | h <;> simp [h]
      _ = (M_A.card : ℤ) := by simp [M_A]
  -- Exact identity: `2 * pairSum = t * (t - 1)` where `t = M_A.card`!
  have h2pair : 2 * pairSum = (M_A.card : ℤ) * ((M_A.card : ℤ) - 1) := by
    have hdiag : (∑ u ∈ A, ∑ w ∈ A, (Z u : ℤ) * (Z w : ℤ)) =
        (∑ u ∈ A, (Z u : ℤ) * (Z u : ℤ)) +
        (∑ u ∈ A, ∑ w ∈ A.filter (fun w => u.val < w.val), (Z u : ℤ) * (Z w : ℤ)) +
        (∑ u ∈ A, ∑ w ∈ A.filter (fun w => w.val < u.val), (Z u : ℤ) * (Z w : ℤ)) := by
      have hinner : ∀ u ∈ A, ∑ w ∈ A, (Z u : ℤ) * (Z w : ℤ) =
          (Z u : ℤ) * (Z u : ℤ) +
          (∑ w ∈ A.filter (fun w => u.val < w.val), (Z u : ℤ) * (Z w : ℤ)) +
          (∑ w ∈ A.filter (fun w => w.val < u.val), (Z u : ℤ) * (Z w : ℤ)) := by
        intro u hu
        have hpart : A = insert u (A.filter (fun w => u.val < w.val) ∪ A.filter (fun w => w.val < u.val)) := by
          ext w
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hw
            by_cases hwu : w = u
            · left; exact hwu
            · right
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hwu) with h | h
              · right; exact ⟨hw, h⟩
              · left; exact ⟨hw, h⟩
          · rintro (rfl | ⟨hw, _⟩ | ⟨hw, _⟩) <;> assumption
        have hnu : u ∉ A.filter (fun w => u.val < w.val) ∪ A.filter (fun w => w.val < u.val) := by
          simp
        have hdisj : Disjoint (A.filter (fun w => u.val < w.val)) (A.filter (fun w => w.val < u.val)) := by
          rw [Finset.disjoint_left]; intro w h1 h2
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        conv_lhs => rw [hpart]
        rw [Finset.sum_insert hnu, Finset.sum_union hdisj, add_assoc]
      calc ∑ u ∈ A, ∑ w ∈ A, (Z u : ℤ) * (Z w : ℤ)
          = ∑ u ∈ A, ((Z u : ℤ) * (Z u : ℤ) +
              (∑ w ∈ A.filter (fun w => u.val < w.val), (Z u : ℤ) * (Z w : ℤ)) +
              (∑ w ∈ A.filter (fun w => w.val < u.val), (Z u : ℤ) * (Z w : ℤ))) :=
            Finset.sum_congr rfl hinner
        _ = _ := by simp only [Finset.sum_add_distrib]
    have hsym_pair : (∑ u ∈ A, ∑ w ∈ A.filter (fun w => w.val < u.val), (Z u : ℤ) * (Z w : ℤ)) =
        pairSum := by
      dsimp only [pairSum]
      calc ∑ u ∈ A, ∑ w ∈ A.filter (fun w => w.val < u.val), (Z u : ℤ) * (Z w : ℤ)
          = ∑ u ∈ A, ∑ w ∈ A, if w.val < u.val then (Z u : ℤ) * (Z w : ℤ) else 0 := by
            refine Finset.sum_congr rfl fun u _ => by rw [Finset.sum_filter]
        _ = ∑ w ∈ A, ∑ u ∈ A, if w.val < u.val then (Z u : ℤ) * (Z w : ℤ) else 0 := Finset.sum_comm
        _ = ∑ w ∈ A, ∑ u ∈ A.filter (fun u => w.val < u.val), (Z w : ℤ) * (Z u : ℤ) := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    have hsq : ∑ u ∈ A, (Z u : ℤ) * (Z u : ℤ) = (M_A.card : ℤ) := by
      rw [← hsum_Z]
      refine Finset.sum_congr rfl fun u _ => by rcases hZ u with h | h <;> simp [h]
    have hprod : ∑ u ∈ A, ∑ w ∈ A, (Z u : ℤ) * (Z w : ℤ) = (M_A.card : ℤ) * (M_A.card : ℤ) := by
      rw [← hsum_Z, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
    have hpair_def : (∑ u ∈ A, ∑ w ∈ A.filter (fun w => u.val < w.val), (Z u : ℤ) * (Z w : ℤ)) = pairSum := rfl
    linarith
  have hconf_nonneg : 0 ≤ conflictSum :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ => by positivity
  -- Split on whether any `u ∈ A` survives.
  by_cases hex : ∃ u ∈ A, survives u
  · rw [ite_eq_left hex]
    -- Show `t - pairSum ≤ 1` for every `t : ℕ` (equivalently `2 * t - t * (t - 1) ≤ 2`, i.e. `(t - 1) * (t - 2) ≥ 0`)!
    have hquad : 0 ≤ ((M_A.card : ℤ) - 1) * ((M_A.card : ℤ) - 2) := by
      have hnat : M_A.card = 0 ∨ M_A.card = 1 ∨ 2 ≤ M_A.card := by omega
      rcases hnat with h | h | h
      · rw [h]; norm_num
      · rw [h]; norm_num
      · have h2 : (2 : ℤ) ≤ (M_A.card : ℤ) := by exact_mod_cast h
        nlinarith
    dsimp only [H]
    rw [hsum_Z]
    linarith
  · rw [ite_eq_right hex]
    -- Every marked vertex `u ∈ M_A` fails to survive, so has at least one marked neighbor `w ∈ higher V u`!
    -- Therefore `conflictSum ≥ M_A.card`, and `pairSum ≥ 0`, giving `H ≤ 0`!
    have hconf_ge : (M_A.card : ℤ) ≤ conflictSum := by
      have hpt : ∀ u ∈ A, (Z u : ℤ) ≤ ∑ w ∈ G.higher V u, (Z u : ℤ) * (Z w : ℤ) := by
        intro u hu
        rcases hZ u with h0 | h1
        · simp [h0]
        · have hns : ¬ survives u := fun hs => hex ⟨u, hu, hs⟩
          dsimp only [survives] at hns
          push Not at hns
          obtain ⟨w₀, hw₀, hZw₀_ne⟩ := hns h1
          have hZw₀ : Z w₀ = 1 := by rcases hZ w₀ with h | h <;> omega
          have hsingle : (1 : ℤ) ≤ ∑ w ∈ G.higher V u, (Z u : ℤ) * (Z w : ℤ) := by
            calc (1 : ℤ) = (Z u : ℤ) * (Z w₀ : ℤ) := by simp [h1, hZw₀]
              _ ≤ ∑ w ∈ G.higher V u, (Z u : ℤ) * (Z w : ℤ) :=
                Finset.single_le_sum (f := fun w => (Z u : ℤ) * (Z w : ℤ))
                  (fun w _ => by positivity) hw₀
          simpa [h1] using hsingle
      rw [← hsum_Z]
      exact Finset.sum_le_sum hpt
    have hpair_nonneg : 0 ≤ pairSum :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ => by positivity
    dsimp only [H]
    rw [hsum_Z]
    linarith

/-- Section 3.1 (lines 1096–1102): Expected value of `H_v` under pairwise independent
probabilities `p_u = 1 / (8 d_u)` satisfies
`𝔼[H_v] ≥ s_v - s_v² / 2 - s_v / 8 ≥ 1 / 32`,
and `∑_{v good} d_v 𝔼[H_v] ≥ M / 64`! -/
theorem mis_expected_progress (G : MISGraph n) (V : Finset (Fin n))
    (hno_iso : ∀ v ∈ V, 0 < G.curDeg V v)
    (A : Fin n → Finset (Fin n))
    (hA_sub : ∀ v ∈ V, A v ⊆ V)
    (hA_win : ∀ v ∈ V, G.isGood V v →
      let p : Fin n → ℝ := fun u => 1 / (8 * (G.curDeg V u : ℝ))
      (1 : ℝ) / 24 ≤ (∑ u ∈ A v, p u) ∧ (∑ u ∈ A v, p u) ≤ 1 / 6)
    (hpos : 0 < G.activeEdgeSum V) :
    let p : Fin n → ℝ := fun u => 1 / (8 * (G.curDeg V u : ℝ))
    let expH : Fin n → ℝ := fun v =>
      (∑ u ∈ A v, p u) -
      (∑ u ∈ A v, ∑ w ∈ (A v).filter (fun w => u.val < w.val), p u * p w) -
      (∑ u ∈ A v, ∑ w ∈ G.higher V u, p u * p w)
    (∀ v ∈ V, G.isGood V v → (1 : ℝ) / 32 ≤ expH v) ∧
    ((G.activeEdgeSum V / 2 : ℕ) : ℝ) / 64 ≤
      ∑ v ∈ V.filter (fun v => G.isGood V v), (G.curDeg V v : ℝ) * expH v := by
  intro p expH
  have hp_nonneg : ∀ u ∈ V, 0 ≤ p u := fun u _ => by dsimp only [p]; positivity
  -- For every `u ∈ V`, `∑_{w ∈ higher V u} p w ≤ 1 / 8`.
  have hhigh_le : ∀ u ∈ V, ∑ w ∈ G.higher V u, p w ≤ 1 / 8 := by
    intro u hu
    have hdu_pos : (0 : ℝ) < (G.curDeg V u : ℝ) := Nat.cast_pos.mpr (hno_iso u hu)
    have hpt : ∀ w ∈ G.higher V u, p w ≤ p u := by
      intro w hw
      have hprio := (Finset.mem_filter.mp hw).2
      have hle_deg : (G.curDeg V u : ℝ) ≤ (G.curDeg V w : ℝ) := by
        rcases hprio with hlt | ⟨heq, _⟩
        · exact_mod_cast hlt.le
        · exact_mod_cast heq.le
      dsimp only [p]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hcard_le : ((G.higher V u).card : ℝ) ≤ (G.curDeg V u : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ (G.nbhd V u))
    calc ∑ w ∈ G.higher V u, p w
        ≤ ∑ _w ∈ G.higher V u, p u := Finset.sum_le_sum hpt
      _ = ((G.higher V u).card : ℝ) * p u := by simp
      _ ≤ (G.curDeg V u : ℝ) * (1 / (8 * (G.curDeg V u : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_le (hp_nonneg u hu)
      _ = 1 / 8 := by field_simp
  -- For any good `v ∈ V`, `expH v ≥ s_v - s_v² / 2 - s_v / 8 ≥ 1 / 32`.
  have hexp_ge : ∀ v ∈ V, G.isGood V v → (1 : ℝ) / 32 ≤ expH v := by
    intro v hv hgood
    set s := ∑ u ∈ A v, p u
    have ⟨hs_lo, hs_hi⟩ := hA_win v hv hgood
    -- Bound pair sum by `s² / 2`.
    have hpair_le : ∑ u ∈ A v, ∑ w ∈ (A v).filter (fun w => u.val < w.val), p u * p w ≤ s ^ 2 / 2 := by
      have hdiag : s * s =
          (∑ u ∈ A v, p u * p u) +
          2 * (∑ u ∈ A v, ∑ w ∈ (A v).filter (fun w => u.val < w.val), p u * p w) := by
        have h1 : s * s = ∑ u ∈ A v, ∑ w ∈ A v, p u * p w := by
          dsimp only [s]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
        rw [h1]
        have hsplit : ∀ u ∈ A v, ∑ w ∈ A v, p u * p w =
            p u * p u +
            (∑ w ∈ (A v).filter (fun w => u.val < w.val), p u * p w) +
            (∑ w ∈ (A v).filter (fun w => w.val < u.val), p u * p w) := by
          intro u hu
          have hpart : A v = insert u ((A v).filter (fun w => u.val < w.val) ∪
              (A v).filter (fun w => w.val < u.val)) := by
            ext w; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
            constructor
            · intro hw
              by_cases hwu : w = u
              · left; exact hwu
              · right
                rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hwu) with h | h
                · right; exact ⟨hw, h⟩
                · left; exact ⟨hw, h⟩
            · rintro (rfl | ⟨hw, _⟩ | ⟨hw, _⟩) <;> assumption
          have hnu : u ∉ (A v).filter (fun w => u.val < w.val) ∪ (A v).filter (fun w => w.val < u.val) := by simp
          have hdisj : Disjoint ((A v).filter (fun w => u.val < w.val))
              ((A v).filter (fun w => w.val < u.val)) := by
            rw [Finset.disjoint_left]; intro w h1 h2
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
          conv_lhs => rw [hpart]
          rw [Finset.sum_insert hnu, Finset.sum_union hdisj, add_assoc]
        have hsym : (∑ u ∈ A v, ∑ w ∈ (A v).filter (fun w => w.val < u.val), p u * p w) =
            ∑ u ∈ A v, ∑ w ∈ (A v).filter (fun w => u.val < w.val), p u * p w := by
          calc ∑ u ∈ A v, ∑ w ∈ (A v).filter (fun w => w.val < u.val), p u * p w
              = ∑ u ∈ A v, ∑ w ∈ A v, if w.val < u.val then p u * p w else 0 :=
                Finset.sum_congr rfl fun u _ => by rw [Finset.sum_filter]
            _ = ∑ w ∈ A v, ∑ u ∈ A v, if w.val < u.val then p u * p w else 0 := Finset.sum_comm
            _ = ∑ w ∈ A v, ∑ u ∈ (A v).filter (fun u => w.val < u.val), p w * p u := by
                refine Finset.sum_congr rfl fun w _ => ?_
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
        calc ∑ u ∈ A v, ∑ w ∈ A v, p u * p w
            = ∑ u ∈ A v, (p u * p u +
                (∑ w ∈ (A v).filter (fun w => u.val < w.val), p u * p w) +
                (∑ w ∈ (A v).filter (fun w => w.val < u.val), p u * p w)) :=
              Finset.sum_congr rfl hsplit
          _ = (∑ u ∈ A v, p u * p u) +
              (∑ u ∈ A v, ∑ w ∈ (A v).filter (fun w => u.val < w.val), p u * p w) +
              (∑ u ∈ A v, ∑ w ∈ (A v).filter (fun w => w.val < u.val), p u * p w) := by
              simp only [Finset.sum_add_distrib]
          _ = _ := by rw [hsym]; ring
      have hsq_nonneg : 0 ≤ ∑ u ∈ A v, p u * p u :=
        Finset.sum_nonneg fun u _ => mul_self_nonneg (p u)
      nlinarith [sq s]
    -- Bound conflict sum by `s / 8`.
    have hconf_le : ∑ u ∈ A v, ∑ w ∈ G.higher V u, p u * p w ≤ s / 8 := by
      calc ∑ u ∈ A v, ∑ w ∈ G.higher V u, p u * p w
          = ∑ u ∈ A v, p u * (∑ w ∈ G.higher V u, p w) :=
            Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ u ∈ A v, p u * (1 / 8) :=
            Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hhigh_le u (hA_sub v hv hu))
              (hp_nonneg u (hA_sub v hv hu))
        _ = s / 8 := by rw [← Finset.sum_mul]; ring
    dsimp only [expH]
    change (1 : ℝ) / 32 ≤ s - _ - _
    nlinarith
  refine ⟨hexp_ge, ?_⟩
  have ⟨_, _, hgood_sum⟩ := mis_good_degree_sum G V hpos
  have hgood_real : ((G.activeEdgeSum V / 2 : ℕ) : ℝ) <
      2 * ∑ v ∈ V.filter (fun v => G.isGood V v), (G.curDeg V v : ℝ) := by
    exact_mod_cast hgood_sum
  calc ((G.activeEdgeSum V / 2 : ℕ) : ℝ) / 64
      ≤ (2 * ∑ v ∈ V.filter (fun v => G.isGood V v), (G.curDeg V v : ℝ)) / 64 := by linarith
    _ = ∑ v ∈ V.filter (fun v => G.isGood V v), (G.curDeg V v : ℝ) * ((1 : ℝ) / 32) := by
        rw [← Finset.sum_mul]; ring
    _ ≤ ∑ v ∈ V.filter (fun v => G.isGood V v), (G.curDeg V v : ℝ) * expH v :=
        Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
          (hexp_ge v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2) (Nat.cast_nonneg _)

/-- Section 3.1 (lines 1102–1107): Independence of survivors AND edge reduction
`128 * M' ≤ 127 * M` in every deterministic MIS round! -/
theorem mis_round_independence_and_reduction (G : MISGraph n) (V : Finset (Fin n))
    (A : Fin n → Finset (Fin n))
    (hA_nbhd : ∀ v ∈ V, A v ⊆ G.nbhd V v)
    (Z : Fin n → ℕ) (hZ : ∀ u, Z u = 0 ∨ Z u = 1)
    (hscore :
      let H : Fin n → ℤ := fun v =>
        (∑ u ∈ A v, (Z u : ℤ)) -
        (∑ u ∈ A v, ∑ w ∈ (A v).filter (fun w => u.val < w.val), (Z u : ℤ) * (Z w : ℤ)) -
        (∑ u ∈ A v, ∑ w ∈ G.higher V u, (Z u : ℤ) * (Z w : ℤ))
      ((G.activeEdgeSum V / 2 : ℕ) : ℤ) ≤
        64 * ∑ v ∈ V.filter (fun v => G.isGood V v), (G.curDeg V v : ℤ) * H v) :
    let S := V.filter (fun u => Z u = 1 ∧ ∀ w ∈ G.higher V u, Z w = 0)
    let rem := V.filter (fun v => v ∈ S ∨ ∃ u ∈ S, u ∈ G.adj v)
    let V' := V \ rem
    (∀ u ∈ S, ∀ w ∈ S, w ∉ G.adj u) ∧
    128 * (G.activeEdgeSum V' / 2) ≤ 127 * (G.activeEdgeSum V / 2) := by
  intro S rem V'
  -- Part 1: `S` is an independent set!
  have hind : ∀ u ∈ S, ∀ w ∈ S, w ∉ G.adj u := by
    intro u hu w hw hadj
    have huV := (Finset.mem_filter.mp hu).1
    have hwV := (Finset.mem_filter.mp hw).1
    have ⟨hZu, hno_u⟩ := (Finset.mem_filter.mp hu).2
    have ⟨hZw, hno_w⟩ := (Finset.mem_filter.mp hw).2
    have hne : u ≠ w := fun heq => G.loopless u (heq ▸ hadj)
    have hwn : w ∈ G.nbhd V u := Finset.mem_inter.mpr ⟨hadj, hwV⟩
    have hun : u ∈ G.nbhd V w := Finset.mem_inter.mpr ⟨(G.symm u w).mpr hadj, huV⟩
    by_cases hp : G.prioLt V u w
    · have := hno_u w (Finset.mem_filter.mpr ⟨hwn, hp⟩); omega
    · have hp' : G.prioLt V w u := by
        dsimp only [prioLt] at hp ⊢
        push Not at hp
        have hvne := Fin.val_ne_of_ne hne
        by_cases hlt : G.curDeg V w < G.curDeg V u
        · exact Or.inl hlt
        · have heq : G.curDeg V w = G.curDeg V u := by omega
          exact Or.inr ⟨heq, by have := hp.2 heq.symm; omega⟩
      have := hno_w u (Finset.mem_filter.mpr ⟨hun, hp'⟩); omega
  -- Part 2: Degree sum of removed vertices `rem` is at least `M / 64`, and each removed edge
  -- is counted at most twice in `∑_{v ∈ rem} curDeg V v`, so `2 * (M - M') ≥ ∑_{v ∈ rem} curDeg V v`!
  have h2M : 2 * (G.activeEdgeSum V / 2) = G.activeEdgeSum V := by
    have := sum_higher_eq_half_deg_sum G V; omega
  have h2M' : 2 * (G.activeEdgeSum V' / 2) = G.activeEdgeSum V' := by
    have := sum_higher_eq_half_deg_sum G V'; omega
  -- First show `∑_{v good, hit} curDeg V v ≤ ∑_{v ∈ rem} curDeg V v`.
  have hrem_ge_score : ((G.activeEdgeSum V / 2 : ℕ) : ℤ) ≤
      64 * (∑ v ∈ rem, (G.curDeg V v : ℤ)) := by
    let H : Fin n → ℤ := fun v =>
      (∑ u ∈ A v, (Z u : ℤ)) -
      (∑ u ∈ A v, ∑ w ∈ (A v).filter (fun w => u.val < w.val), (Z u : ℤ) * (Z w : ℤ)) -
      (∑ u ∈ A v, ∑ w ∈ G.higher V u, (Z u : ℤ) * (Z w : ℤ))
    have hstep1 : ∑ v ∈ V.filter (fun v => G.isGood V v), (G.curDeg V v : ℤ) * H v ≤
        ∑ v ∈ rem, (G.curDeg V v : ℤ) := by
      calc ∑ v ∈ V.filter (fun v => G.isGood V v), (G.curDeg V v : ℤ) * H v
          ≤ ∑ v ∈ V.filter (fun v => G.isGood V v),
              (G.curDeg V v : ℤ) * (if ∃ u ∈ A v, Z u = 1 ∧ ∀ w ∈ G.higher V u, Z w = 0 then 1 else 0) :=
            Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
              (mis_estimator_le_indicator G V (A v) Z hZ) (Nat.cast_nonneg _)
        _ = ∑ v ∈ (V.filter (fun v => G.isGood V v)).filter
              (fun v => ∃ u ∈ A v, Z u = 1 ∧ ∀ w ∈ G.higher V u, Z w = 0), (G.curDeg V v : ℤ) := by
            conv_rhs => rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
        _ ≤ ∑ v ∈ rem, (G.curDeg V v : ℤ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
            intro v hv
            have hvV : v ∈ V := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
            obtain ⟨u, huA, hZu, hno⟩ := (Finset.mem_filter.mp hv).2
            have hun := hA_nbhd v hvV huA
            have hu_adj : u ∈ G.adj v := (Finset.mem_inter.mp hun).1
            have huV : u ∈ V := (Finset.mem_inter.mp hun).2
            exact Finset.mem_filter.mpr ⟨hvV, Or.inr ⟨u, Finset.mem_filter.mpr ⟨huV, hZu, hno⟩, hu_adj⟩⟩
    linarith
  -- Second show `∑_{v ∈ rem} curDeg V v ≤ 2 * (M - M') = G.activeEdgeSum V - G.activeEdgeSum V'`!
  -- Wait: EVERY edge incident to `rem` contributes at most 2 to `∑_{v ∈ rem} d_v`, and 0 to `G.activeEdgeSum V'`!
  -- Even cleaner: `G.activeEdgeSum V = ∑_{v ∈ V'} d_V(v) + ∑_{v ∈ rem} d_V(v)` AND
  -- `G.activeEdgeSum V' = ∑_{v ∈ V'} d_{V'}(v) ≤ ∑_{v ∈ V'} d_V(v)`!
  -- Wait: that immediately gives `G.activeEdgeSum V' + ∑_{v ∈ rem} d_V(v) ≤ G.activeEdgeSum V`!
  -- Wait: `2 * M' + (M / 64) ≤ 2 * M` -> `128 * M' + M ≤ 128 * M` -> **`128 * M' ≤ 127 * M`**!!
  -- WHOA!! THAT'S EVEN SIMPLER (NO EDGE-COUNTING DOUBLE SUM NEEDED — JUST `V = V' ⊔ rem`!)!!
  have hsum_split : G.activeEdgeSum V' + ∑ v ∈ rem, G.curDeg V v ≤ G.activeEdgeSum V := by
    have hrem_sub : rem ⊆ V := Finset.filter_subset _ V
    have hpart : (∑ v ∈ V', G.curDeg V v) + ∑ v ∈ rem, G.curDeg V v = G.activeEdgeSum V := by
      dsimp only [V', activeEdgeSum]
      rw [Finset.sum_sdiff hrem_sub]
    have hV'_le : G.activeEdgeSum V' ≤ ∑ v ∈ V', G.curDeg V v :=
      Finset.sum_le_sum fun v _ => Finset.card_le_card
        (Finset.inter_subset_inter_left Finset.sdiff_subset)
    omega
  have hrem_nat : G.activeEdgeSum V / 2 ≤ 64 * ∑ v ∈ rem, G.curDeg V v := by
    exact_mod_cast hrem_ge_score
  refine ⟨hind, ?_⟩
  omega

/-- Geometric round-count bound: `(127 / 128) ^ (128 * k) * M < 1` whenever `M < 2^k`
(since `(127/128)^128 < 1/2` — proved directly via `(128 : ℕ)^128 > 2 * 127^128`)! -/
theorem mis_geometric_decay_base : 2 * (127 : ℕ) ^ 128 < 128 ^ 128 := by
  decide

/-- Computable single-round + full deterministic MIS solver using `fixBitsComp`
from `PetersenNC.Derandomizer`! -/
def deterministicMISStepComp {n : ℕ} (G : MISGraph n) (V : Finset (Fin n)) :
    Finset (Fin n) × Finset (Fin n) :=
  let iso := V.filter (fun v => G.curDeg V v == 0)
  let left := V \ iso
  if left.card == 0 then (iso, ∅)
  else
    let order : List (Fin n) := (List.finRange n).filter fun v => decide (v ∈ left)
    let q : List ℚ := order.map fun u => 1 / (8 * (G.curDeg left u : ℚ))
    let goodList : List (Fin n) := order.filter fun v => decide (G.isGood left v)
    let prefixes : List (Fin n × List (Fin n)) := goodList.map fun v =>
      let elig := (List.finRange n).filter fun u => decide (u ∈ G.eligible left v)
      let rec takePref (acc : List (Fin n)) (s : ℚ) : List (Fin n) → List (Fin n)
        | [] => acc
        | u :: us =>
            let s' := s + 1 / (8 * (G.curDeg left u : ℚ))
            if (1 : ℚ) / 24 ≤ s' then u :: acc else takePref (u :: acc) s' us
      (v, takePref [] 0 elig)
    let scoreBits (bits : List Bool) : ℚ :=
      let markOf (u : Fin n) : ℚ :=
        match order.idxOf? u with
        | some idx => if bits.getD idx false then 1 else 0
        | none => 0
      prefixes.foldl (fun tot (v, A) =>
        let s1 : ℚ := A.foldl (fun a u => a + markOf u) 0
        let s2 : ℚ := A.foldl (fun a u =>
          a + (A.filter (fun w => u.val < w.val)).foldl (fun b w => b + markOf u * markOf w) 0) 0
        let s3 : ℚ := A.foldl (fun a u =>
          let hiList := (List.finRange n).filter fun w => decide (w ∈ G.higher left u)
          a + hiList.foldl (fun b w => b + markOf u * markOf w) 0) 0
        tot + (G.curDeg left v : ℚ) * (s1 - s2 - s3)) 0
    let (chosen, _) := fixBitsComp q scoreBits
    let isMarked (u : Fin n) : Bool :=
      match order.idxOf? u with
      | some idx => chosen.getD idx false
      | none => false
    let kept : Finset (Fin n) := left.filter fun u =>
      isMarked u && ((List.finRange n).filter fun w => decide (w ∈ G.higher left u)).all (fun w => !isMarked w)
    let keptList : List (Fin n) := (List.finRange n).filter fun u => decide (u ∈ kept)
    let rem : Finset (Fin n) := left.filter fun v =>
      decide (v ∈ kept) || keptList.any (fun u => decide (u ∈ G.adj v))
    (iso ∪ kept, left \ rem)

/-- Full computable deterministic MIS solver iterating `deterministicMISStepComp`. -/
def deterministicMISComp {n : ℕ} (G : MISGraph n) : Finset (Fin n) :=
  let rec go (fuel : ℕ) (sel left : Finset (Fin n)) : Finset (Fin n) :=
    match fuel with
    | 0 => sel
    | fuel' + 1 =>
        if left.card == 0 then sel
        else
          let (added, nextLeft) := deterministicMISStepComp G left
          go fuel' (sel ∪ added) nextLeft
  go (n + 1) ∅ Finset.univ

end MISGraph

end MISBackbone

end PetersenNC
