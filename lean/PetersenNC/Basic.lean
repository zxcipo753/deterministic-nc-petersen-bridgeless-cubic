module

public import PetersenNC.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.Pigeonhole

@[expose] public section

/-!
# PetersenNC.Basic

Core multigraph handshaking, cut parity, BFS-vs-walk equivalence, cut-vs-connectivity
equivalence for `IsPetersenClass`, exact edge-by-edge cut submodularity & posimodularity
identities, and matching cut parity.
-/

namespace PetersenNC

open scoped BigOperators
open Multigraph

section MultigraphBasics

variable {n m : ℕ}

lemma incVertex_u (G : Multigraph n m) (e : Fin m) : G.incVertex e (G.u e) :=
  Or.inl rfl

lemma incVertex_v (G : Multigraph n m) (e : Fin m) : G.incVertex e (G.v e) :=
  Or.inr rfl

lemma otherEnd_u (G : Multigraph n m) (e : Fin m) : G.otherEnd e (G.u e) = G.v e := by
  simp [Multigraph.otherEnd]

lemma otherEnd_v (G : Multigraph n m) (e : Fin m) : G.otherEnd e (G.v e) = G.u e := by
  simp [Multigraph.otherEnd, G.loopless e]

lemma incVertex_otherEnd {G : Multigraph n m} {e : Fin m} {x : Fin n}
    (h : G.incVertex e x) : G.incVertex e (G.otherEnd e x) := by
  rcases h with rfl | rfl
  · rw [otherEnd_u]; exact incVertex_v G e
  · rw [otherEnd_v]; exact incVertex_u G e

lemma otherEnd_otherEnd {G : Multigraph n m} {e : Fin m} {x : Fin n}
    (h : G.incVertex e x) : G.otherEnd e (G.otherEnd e x) = x := by
  rcases h with rfl | rfl
  · rw [otherEnd_u, otherEnd_v]
  · rw [otherEnd_v, otherEnd_u]

lemma otherEnd_ne {G : Multigraph n m} {e : Fin m} {x : Fin n}
    (h : G.incVertex e x) : G.otherEnd e x ≠ x := by
  rcases h with rfl | rfl
  · rw [otherEnd_u]; exact (G.loopless e).symm
  · rw [otherEnd_v]; exact G.loopless e

lemma joins_iff_inc_other {G : Multigraph n m} {e : Fin m} {x y : Fin n} :
    G.joins e x y ↔ G.incVertex e x ∧ G.otherEnd e x = y := by
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨incVertex_u G e, otherEnd_u G e⟩
    · exact ⟨incVertex_v G e, otherEnd_v G e⟩
  · rintro ⟨hinc, hoth⟩
    rcases hinc with rfl | rfl
    · left; exact ⟨rfl, by simpa [otherEnd_u] using hoth⟩
    · right; exact ⟨by simpa [otherEnd_v] using hoth, rfl⟩

lemma joins_symm {G : Multigraph n m} {e : Fin m} {x y : Fin n} :
    G.joins e x y ↔ G.joins e y x := by
  simp [Multigraph.joins, or_comm]

lemma adjDrop_symm {G : Multigraph n m} {drop : Finset (Fin m)} {x y : Fin n} :
    G.AdjDrop drop x y ↔ G.AdjDrop drop y x := by
  simp only [Multigraph.AdjDrop, joins_symm]

lemma bd_singleton (G : Multigraph n m) (x : Fin n) :
    G.bd {x} = G.incEdges x := by
  ext e
  simp only [Multigraph.bd, Multigraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  simp only [Multigraph.incVertex]
  have hne := G.loopless e
  constructor
  · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
    · exact Or.inl h1
    · exact Or.inr h1
  · rintro (h1 | h1)
    · left; exact ⟨h1, fun h2 => hne (h1.trans h2.symm)⟩
    · right; exact ⟨h1, fun h2 => hne (h2.trans h1.symm)⟩

lemma bd_compl (G : Multigraph n m) (S : Finset (Fin n)) :
    G.bd (Finset.univ \ S) = G.bd S := by
  ext e
  simp only [Multigraph.bd, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff, not_not]
  tauto

lemma bd_empty (G : Multigraph n m) : G.bd ∅ = ∅ := by
  ext e; simp [Multigraph.bd]

lemma bd_univ (G : Multigraph n m) : G.bd Finset.univ = ∅ := by
  ext e; simp [Multigraph.bd]

/-- For each edge `e` and vertex set `S`, the number of endpoints of `e` in `S` is
`2` if `e` is internal to `S`, `1` if `e ∈ δ(S)`, and `0` otherwise. -/
lemma edge_endpoint_count_in (G : Multigraph n m) (S : Finset (Fin n)) (e : Fin m) :
    (S.filter (fun x => G.incVertex e x)).card =
      (if e ∈ G.internalEdges S then 2 else 0) + (if e ∈ G.bd S then 1 else 0) := by
  have hne := G.loopless e
  by_cases hu : G.u e ∈ S <;> by_cases hv : G.v e ∈ S
  · have hset : S.filter (fun x => G.incVertex e x) = {G.u e, G.v e} := by
      ext x
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Multigraph.incVertex]
      constructor
      · rintro ⟨_, rfl | rfl⟩ <;> simp
      · rintro (rfl | rfl) <;> simp [hu, hv]
    rw [hset, Finset.card_pair hne]
    simp [Multigraph.internalEdges, Multigraph.bd, hu, hv]
  · have hset : S.filter (fun x => G.incVertex e x) = {G.u e} := by
      ext x
      rw [Finset.mem_filter, Finset.mem_singleton, Multigraph.incVertex]
      constructor
      · rintro ⟨hx, rfl | rfl⟩
        · rfl
        · exact absurd hx hv
      · rintro rfl; exact ⟨hu, Or.inl rfl⟩
    rw [hset, Finset.card_singleton]
    simp [Multigraph.internalEdges, Multigraph.bd, hu, hv]
  · have hset : S.filter (fun x => G.incVertex e x) = {G.v e} := by
      ext x
      rw [Finset.mem_filter, Finset.mem_singleton, Multigraph.incVertex]
      constructor
      · rintro ⟨hx, rfl | rfl⟩
        · exact absurd hx hu
        · rfl
      · rintro rfl; exact ⟨hv, Or.inr rfl⟩
    rw [hset, Finset.card_singleton]
    simp [Multigraph.internalEdges, Multigraph.bd, hu, hv]
  · have hset : S.filter (fun x => G.incVertex e x) = ∅ := by
      ext x
      rw [Finset.mem_filter, Multigraph.incVertex]
      simp only [Finset.notMem_empty, iff_false]
      rintro ⟨hx, rfl | rfl⟩
      · exact hu hx
      · exact hv hx
    rw [hset, Finset.card_empty]
    simp [Multigraph.internalEdges, Multigraph.bd, hu, hv]

/-- Handshaking identity on any vertex subset `S`:
`∑_{x ∈ S} deg(x) = 2 |E(G[S])| + |δ_G(S)|`. -/
theorem handshaking_set (G : Multigraph n m) (S : Finset (Fin n)) :
    ∑ x ∈ S, G.deg x = 2 * (G.internalEdges S).card + (G.bd S).card := by
  have h1 : ∑ x ∈ S, G.deg x = ∑ e : Fin m, (S.filter (fun x => G.incVertex e x)).card := by
    calc ∑ x ∈ S, G.deg x
        = ∑ x ∈ S, ∑ e : Fin m, if G.incVertex e x then 1 else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Multigraph.deg, Multigraph.incEdges, Finset.card_filter]
      _ = ∑ e : Fin m, ∑ x ∈ S, if G.incVertex e x then 1 else 0 := Finset.sum_comm
      _ = ∑ e : Fin m, (S.filter (fun x => G.incVertex e x)).card := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.card_filter]
  rw [h1]
  calc ∑ e : Fin m, (S.filter (fun x => G.incVertex e x)).card
      = ∑ e : Fin m, ((if e ∈ G.internalEdges S then 2 else 0) + (if e ∈ G.bd S then 1 else 0)) :=
        Finset.sum_congr rfl fun e _ => edge_endpoint_count_in G S e
    _ = (∑ e : Fin m, if e ∈ G.internalEdges S then 2 else 0) +
        (∑ e : Fin m, if e ∈ G.bd S then 1 else 0) := Finset.sum_add_distrib
    _ = 2 * (G.internalEdges S).card + (G.bd S).card := by
        simp [Finset.sum_ite_mem, Finset.univ_inter, mul_comm]

/-- Global handshaking identity: `∑ x, deg(x) = 2 m`. -/
theorem handshaking_univ (G : Multigraph n m) :
    ∑ x : Fin n, G.deg x = 2 * m := by
  have h := handshaking_set G Finset.univ
  have hint : G.internalEdges Finset.univ = Finset.univ := by
    ext e; simp [Multigraph.internalEdges]
  rw [hint, bd_univ, Finset.card_univ, Fintype.card_fin, Finset.card_empty] at h
  omega

/-- Cubic handshaking on a vertex set `S`: `3 |S| = 2 |E(G[S])| + |δ_G(S)|`. -/
theorem cubic_handshaking_set {G : Multigraph n m} (hcub : G.IsCubic) (S : Finset (Fin n)) :
    3 * S.card = 2 * (G.internalEdges S).card + (G.bd S).card := by
  have h := handshaking_set G S
  have hsum : ∑ x ∈ S, G.deg x = 3 * S.card := by
    calc ∑ x ∈ S, G.deg x = ∑ _x ∈ S, 3 := Finset.sum_congr rfl fun x _ => hcub x
      _ = 3 * S.card := by simp [mul_comm]
  omega

/-- In a cubic multigraph, every cut size has the same parity as the shore order. -/
theorem cubic_cut_parity {G : Multigraph n m} (hcub : G.IsCubic) (S : Finset (Fin n)) :
    (G.bd S).card % 2 = S.card % 2 := by
  have h := cubic_handshaking_set hcub S
  omega

/-- In a cubic multigraph, `3 n = 2 m` and `n` is even. -/
theorem cubic_edge_count {G : Multigraph n m} (hcub : G.IsCubic) :
    3 * n = 2 * m ∧ Even n := by
  have h := handshaking_univ G
  have hsum : ∑ x : Fin n, G.deg x = 3 * n := by
    calc ∑ x : Fin n, G.deg x = ∑ _x : Fin n, 3 := Finset.sum_congr rfl fun x _ => hcub x
      _ = 3 * n := by simp [mul_comm]
  refine ⟨by omega, ?_⟩
  exact ⟨m - n, by omega⟩

/-! ### Exact Edge-by-Edge Cut Identities (Submodularity & Posimodularity) -/

/-- Exact indicator identity for intersection and union:
`χ_{δ X}(e) + χ_{δ Y}(e) = χ_{δ(X∩Y)}(e) + χ_{δ(X∪Y)}(e) + 2 χ_{E(X\Y, Y\X)}(e)`. -/
theorem cut_indicator_inter_union (G : Multigraph n m) (X Y : Finset (Fin n)) (e : Fin m) :
    (if e ∈ G.bd X then (1 : ℤ) else 0) + (if e ∈ G.bd Y then 1 else 0) =
      (if e ∈ G.bd (X ∩ Y) then 1 else 0) + (if e ∈ G.bd (X ∪ Y) then 1 else 0) +
      2 * (if e ∈ G.edgesBetween (X \ Y) (Y \ X) then 1 else 0) := by
  simp only [Multigraph.bd, Multigraph.edgesBetween, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
  by_cases hux : G.u e ∈ X <;> by_cases huy : G.u e ∈ Y <;>
  by_cases hvx : G.v e ∈ X <;> by_cases hvy : G.v e ∈ Y <;>
  simp [hux, huy, hvx, hvy]

/-- Exact indicator identity for the two set differences:
`χ_{δ X}(e) + χ_{δ Y}(e) = χ_{δ(X\Y)}(e) + χ_{δ(Y\X)}(e) + 2 χ_{E(X∩Y, V\(X∪Y))}(e)`. -/
theorem cut_indicator_sdiff (G : Multigraph n m) (X Y : Finset (Fin n)) (e : Fin m) :
    (if e ∈ G.bd X then (1 : ℤ) else 0) + (if e ∈ G.bd Y then 1 else 0) =
      (if e ∈ G.bd (X \ Y) then 1 else 0) + (if e ∈ G.bd (Y \ X) then 1 else 0) +
      2 * (if e ∈ G.edgesBetween (X ∩ Y) (Finset.univ \ (X ∪ Y)) then 1 else 0) := by
  simp only [Multigraph.bd, Multigraph.edgesBetween, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
  by_cases hux : G.u e ∈ X <;> by_cases huy : G.u e ∈ Y <;>
  by_cases hvx : G.v e ∈ X <;> by_cases hvy : G.v e ∈ Y <;>
  simp [hux, huy, hvx, hvy]

/-- Exact cardinality equality for cut submodularity. -/
theorem cut_card_inter_union_eq (G : Multigraph n m) (X Y : Finset (Fin n)) :
    (G.bd X).card + (G.bd Y).card =
      (G.bd (X ∩ Y)).card + (G.bd (X ∪ Y)).card +
      2 * (G.edgesBetween (X \ Y) (Y \ X)).card := by
  have h : (∑ e : Fin m, ((if e ∈ G.bd X then (1 : ℤ) else 0) +
      (if e ∈ G.bd Y then 1 else 0))) =
      ∑ e : Fin m, ((if e ∈ G.bd (X ∩ Y) then (1 : ℤ) else 0) +
      (if e ∈ G.bd (X ∪ Y) then 1 else 0) +
      2 * (if e ∈ G.edgesBetween (X \ Y) (Y \ X) then 1 else 0)) :=
    Finset.sum_congr rfl fun e _ => cut_indicator_inter_union G X Y e
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.univ_inter] at h
  omega

/-- Exact cardinality equality for cut posimodularity. -/
theorem cut_card_sdiff_eq (G : Multigraph n m) (X Y : Finset (Fin n)) :
    (G.bd X).card + (G.bd Y).card =
      (G.bd (X \ Y)).card + (G.bd (Y \ X)).card +
      2 * (G.edgesBetween (X ∩ Y) (Finset.univ \ (X ∪ Y))).card := by
  have h : (∑ e : Fin m, ((if e ∈ G.bd X then (1 : ℤ) else 0) +
      (if e ∈ G.bd Y then 1 else 0))) =
      ∑ e : Fin m, ((if e ∈ G.bd (X \ Y) then (1 : ℤ) else 0) +
      (if e ∈ G.bd (Y \ X) then 1 else 0) +
      2 * (if e ∈ G.edgesBetween (X ∩ Y) (Finset.univ \ (X ∪ Y)) then 1 else 0)) :=
    Finset.sum_congr rfl fun e _ => cut_indicator_sdiff G X Y e
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.univ_inter] at h
  omega

/-- Cut submodularity: `|δ(X ∩ Y)| + |δ(X ∪ Y)| ≤ |δ(X)| + |δ(Y)|`. -/
theorem cut_submodular (G : Multigraph n m) (X Y : Finset (Fin n)) :
    (G.bd (X ∩ Y)).card + (G.bd (X ∪ Y)).card ≤ (G.bd X).card + (G.bd Y).card := by
  have h := cut_card_inter_union_eq G X Y; omega

/-- Cut posimodularity: `|δ(X \ Y)| + |δ(Y \ X)| ≤ |δ(X)| + |δ(Y)|`. -/
theorem cut_posimodular (G : Multigraph n m) (X Y : Finset (Fin n)) :
    (G.bd (X \ Y)).card + (G.bd (Y \ X)).card ≤ (G.bd X).card + (G.bd Y).card := by
  have h := cut_card_sdiff_eq G X Y; omega

/-! ### Walk Algebra, BFS-Reachability Equivalence, and Cut-Connectivity Equivalence -/

lemma isValidWalk_start_mem {G : Multigraph n m} {drop : Finset (Fin m)}
    {allow : Finset (Fin n)} {a b : Fin n} {ws : List (Fin m)}
    (hw : G.IsValidWalk drop allow a b ws) : a ∈ allow := by
  cases ws with
  | nil => exact hw.2
  | cons _ _ => exact hw.1

lemma isValidWalk_end_mem {G : Multigraph n m} {drop : Finset (Fin m)}
    {allow : Finset (Fin n)} {a b : Fin n} {ws : List (Fin m)}
    (hw : G.IsValidWalk drop allow a b ws) : b ∈ allow := by
  induction ws generalizing a with
  | nil => exact hw.1 ▸ hw.2
  | cons e es ih => exact ih hw.2.2.2

lemma isValidWalk_append {G : Multigraph n m} {drop : Finset (Fin m)}
    {allow : Finset (Fin n)} {a b c : Fin n} {ws₁ ws₂ : List (Fin m)}
    (h₁ : G.IsValidWalk drop allow a b ws₁)
    (h₂ : G.IsValidWalk drop allow b c ws₂) :
    G.IsValidWalk drop allow a c (ws₁ ++ ws₂) := by
  induction ws₁ generalizing a with
  | nil =>
      rcases h₁ with ⟨rfl, _⟩
      exact h₂
  | cons e es ih =>
      exact ⟨h₁.1, h₁.2.1, h₁.2.2.1, ih h₁.2.2.2⟩

lemma isValidWalk_reverse {G : Multigraph n m} {drop : Finset (Fin m)}
    {allow : Finset (Fin n)} {a b : Fin n} {ws : List (Fin m)}
    (hw : G.IsValidWalk drop allow a b ws) :
    G.IsValidWalk drop allow b a ws.reverse := by
  induction ws generalizing a with
  | nil =>
      rcases hw with ⟨rfl, ha⟩
      exact ⟨rfl, ha⟩
  | cons e es ih =>
      rcases hw with ⟨ha, hnd, hinc, hrest⟩
      rw [List.reverse_cons]
      refine isValidWalk_append (ih hrest) ?_
      refine ⟨isValidWalk_start_mem hrest, hnd, incVertex_otherEnd hinc, ?_⟩
      rw [otherEnd_otherEnd hinc]
      exact ⟨rfl, ha⟩

lemma isValidWalk_mono {G : Multigraph n m} {drop₁ drop₂ : Finset (Fin m)}
    {allow₁ allow₂ : Finset (Fin n)} {a b : Fin n} {ws : List (Fin m)}
    (hd : drop₂ ⊆ drop₁) (ha : allow₁ ⊆ allow₂)
    (hw : G.IsValidWalk drop₁ allow₁ a b ws) :
    G.IsValidWalk drop₂ allow₂ a b ws := by
  induction ws generalizing a with
  | nil => exact ⟨hw.1, ha hw.2⟩
  | cons e es ih =>
      exact ⟨ha hw.1, fun hm => hw.2.1 (hd hm), hw.2.2.1, ih hw.2.2.2⟩

lemma reachable_refl {G : Multigraph n m} {drop : Finset (Fin m)}
    {allow : Finset (Fin n)} {a : Fin n} (ha : a ∈ allow) :
    G.Reachable drop allow a a :=
  ⟨[], rfl, ha⟩

lemma reachable_symm {G : Multigraph n m} {drop : Finset (Fin m)}
    {allow : Finset (Fin n)} {a b : Fin n}
    (h : G.Reachable drop allow a b) : G.Reachable drop allow b a := by
  rcases h with ⟨ws, hw⟩
  exact ⟨ws.reverse, isValidWalk_reverse hw⟩

lemma reachable_trans {G : Multigraph n m} {drop : Finset (Fin m)}
    {allow : Finset (Fin n)} {a b c : Fin n}
    (h₁ : G.Reachable drop allow a b) (h₂ : G.Reachable drop allow b c) :
    G.Reachable drop allow a c := by
  rcases h₁ with ⟨ws₁, hw₁⟩
  rcases h₂ with ⟨ws₂, hw₂⟩
  exact ⟨ws₁ ++ ws₂, isValidWalk_append hw₁ hw₂⟩

/-- Every walk can be shortened to a walk of length `< n` (loop removal by pigeonhole). -/
lemma reachable_exists_short_walk {G : Multigraph n m} {drop : Finset (Fin m)}
    {allow : Finset (Fin n)} {a b : Fin n}
    (h : G.Reachable drop allow a b) :
    ∃ ws : List (Fin m), G.IsValidWalk drop allow a b ws ∧ ws.length ≤ n := by
  classical
  -- Choose a walk of minimum length.
  let P : ℕ → Prop := fun k => ∃ ws : List (Fin m), G.IsValidWalk drop allow a b ws ∧ ws.length = k
  have hP : ∃ k, P k := by rcases h with ⟨ws, hw⟩; exact ⟨ws.length, ws, hw, rfl⟩
  let k := Nat.find hP
  obtain ⟨ws, hw, hlen⟩ := Nat.find_spec hP
  refine ⟨ws, hw, ?_⟩
  by_contra hgt
  push Not at hgt
  -- Consider the `k + 1 > n` vertices visited along `ws`.
  let visit : ∀ (l : List (Fin m)) (x : Fin n) (j : ℕ), Fin n :=
    fun l => List.recOn l (fun x _ => x) fun e _ rec x j =>
      match j with
      | 0 => x
      | j' + 1 => rec (G.otherEnd e x) j'
  have hcard : Fintype.card (Fin n) < Fintype.card (Fin (ws.length + 1)) := by
    simp; omega
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun idx : Fin (ws.length + 1) =>
    visit ws a idx.val) hcard
  -- Without loss of generality `i < j`.
  have hlt : ∃ p q : ℕ, p < q ∧ q ≤ ws.length ∧ visit ws a p = visit ws a q := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h1 | h1
    · exact ⟨i.val, j.val, h1, by omega, heq⟩
    · exact ⟨j.val, i.val, h1, by omega, heq.symm⟩
  obtain ⟨p, q, hpq, hqle, hveq⟩ := hlt
  -- Splitting a walk at prefix `p` and suffix `q` yields a strictly shorter walk.
  have hsplit : ∀ (l : List (Fin m)) (x y : Fin n) (t : ℕ),
      t ≤ l.length → G.IsValidWalk drop allow x y l →
      G.IsValidWalk drop allow x (visit l x t) (l.take t) ∧
      G.IsValidWalk drop allow (visit l x t) y (l.drop t) := by
    intro l
    induction l with
    | nil =>
        intro x y t ht hwl
        have ht0 : t = 0 := by simpa using ht
        subst ht0
        exact ⟨⟨rfl, hwl.2⟩, hwl⟩
    | cons e es ih =>
        intro x y t ht hwl
        cases t with
        | zero =>
            exact ⟨⟨rfl, hwl.1⟩, hwl⟩
        | succ t' =>
            have ht' : t' ≤ es.length := by simpa using ht
            have ⟨h1, h2⟩ := ih (G.otherEnd e x) y t' ht' hwl.2.2.2
            exact ⟨⟨hwl.1, hwl.2.1, hwl.2.2.1, h1⟩, h2⟩
  have h1 := (hsplit ws a b p (by omega) hw).1
  have h2 := (hsplit ws a b q hqle hw).2
  rw [← hveq] at h2
  have hshort := isValidWalk_append h1 h2
  have hlen_short : (ws.take p ++ ws.drop q).length < k := by
    simp only [List.length_append, List.length_take, List.length_drop]
    omega
  exact Nat.find_min hP hlen_short ⟨ws.take p ++ ws.drop q, hshort, rfl⟩

/-- Exact characterization of `r`-step BFS ball: `y ∈ bfsBall G drop allow r {x}` iff
there is a valid walk of length `≤ r` from `x` to `y`. -/
theorem mem_bfsBall_singleton_iff (G : Multigraph n m) (drop : Finset (Fin m))
    (allow : Finset (Fin n)) (x y : Fin n) (r : ℕ) :
    y ∈ G.bfsBall drop allow r {x} ↔
      ∃ ws : List (Fin m), G.IsValidWalk drop allow x y ws ∧ ws.length ≤ r := by
  induction r generalizing y with
  | zero =>
      simp only [Multigraph.bfsBall, Function.iterate_zero, id_eq, Finset.mem_inter,
        Finset.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
      constructor
      · rintro ⟨rfl, hx⟩
        exact ⟨[], ⟨rfl, hx⟩, rfl⟩
      · rintro ⟨_, hw, rfl⟩
        rcases hw with ⟨rfl, hx⟩
        exact ⟨rfl, hx⟩
  | succ r ih =>
      simp only [Multigraph.bfsBall, Function.iterate_succ_apply']
      simp only [Multigraph.bfsStep, Finset.mem_filter]
      constructor
      · rintro ⟨hy, hmem | ⟨e, hnd, hinc, hprev⟩⟩
        · obtain ⟨ws, hw, hlen⟩ := (ih y).mp hmem
          exact ⟨ws, hw, by omega⟩
        · obtain ⟨ws, hw, hlen⟩ := (ih (G.otherEnd e y)).mp hprev
          refine ⟨ws ++ [e], ?_, by simp; omega⟩
          refine isValidWalk_append hw ?_
          refine ⟨isValidWalk_end_mem hw, hnd, incVertex_otherEnd hinc, ?_⟩
          rw [otherEnd_otherEnd hinc]
          exact ⟨rfl, hy⟩
      · rintro ⟨ws, hw, hlen⟩
        refine ⟨isValidWalk_end_mem hw, ?_⟩
        by_cases hle : ws.length ≤ r
        · left; exact (ih y).mpr ⟨ws, hw, hle⟩
        · right
          have hne : ws ≠ [] := by intro h; simp [h] at hle
          obtain ⟨init, e, rfl⟩ := List.eq_nil_or_concat ws |>.resolve_left hne
          rw [List.concat_eq_append] at hw hlen
          -- Extract the last step of the walk.
          have hsplit : ∀ (l : List (Fin m)) (a : Fin n),
              G.IsValidWalk drop allow a y (l ++ [e]) →
              G.IsValidWalk drop allow a (G.otherEnd e y) l ∧ e ∉ drop ∧ G.incVertex e y := by
            intro l
            induction l with
            | nil =>
                intro a hwa
                rcases hwa with ⟨ha, hnd, hinc, rfl, _⟩
                refine ⟨⟨?_, ha⟩, hnd, incVertex_otherEnd hinc⟩
                exact (otherEnd_otherEnd hinc).symm
            | cons e' es ihl =>
                intro a hwa
                have ⟨h1, h2, h3⟩ := ihl (G.otherEnd e' a) hwa.2.2.2
                exact ⟨⟨hwa.1, hwa.2.1, hwa.2.2.1, h1⟩, h2, h3⟩
          have ⟨hwinit, hnd, hinc⟩ := hsplit init x hw
          refine ⟨e, hnd, hinc, (ih (G.otherEnd e y)).mpr ⟨init, hwinit, ?_⟩⟩
          simp only [List.length_append, List.length_singleton] at hlen
          omega

/-- Computable `reachSet` equals exact walk reachability! -/
theorem mem_reachSet_iff (G : Multigraph n m) (drop : Finset (Fin m))
    (allow : Finset (Fin n)) (x y : Fin n) :
    y ∈ G.reachSet drop allow x ↔ G.Reachable drop allow x y := by
  rw [Multigraph.reachSet, mem_bfsBall_singleton_iff]
  constructor
  · rintro ⟨ws, hw, _⟩; exact ⟨ws, hw⟩
  · exact reachable_exists_short_walk

lemma reachSet_subset_allow (G : Multigraph n m) (drop : Finset (Fin m))
    (allow : Finset (Fin n)) (x : Fin n) :
    G.reachSet drop allow x ⊆ allow := by
  intro y hy
  obtain ⟨ws, hw⟩ := (mem_reachSet_iff G drop allow x y).mp hy
  exact isValidWalk_end_mem hw

lemma reachSet_eq_of_mem {G : Multigraph n m} {drop : Finset (Fin m)}
    {allow : Finset (Fin n)} {x y : Fin n}
    (hy : y ∈ G.reachSet drop allow x) :
    G.reachSet drop allow y = G.reachSet drop allow x := by
  ext z
  simp only [mem_reachSet_iff]
  have hxy := (mem_reachSet_iff G drop allow x y).mp hy
  exact ⟨fun hyz => reachable_trans hxy hyz, fun hxz => reachable_trans (reachable_symm hxy) hxz⟩

lemma reachSet_self_mem {G : Multigraph n m} {drop : Finset (Fin m)}
    {allow : Finset (Fin n)} {x : Fin n} (hx : x ∈ allow) :
    x ∈ G.reachSet drop allow x :=
  (mem_reachSet_iff G drop allow x x).mpr (reachable_refl hx)

/-- Connected components of `G[allow] - drop` partition `allow`: any two distinct
components are disjoint. -/
lemma components_pairwise_disjoint (G : Multigraph n m) (drop : Finset (Fin m))
    (allow : Finset (Fin n)) :
    ∀ C₁ ∈ G.components drop allow, ∀ C₂ ∈ G.components drop allow,
      C₁ ≠ C₂ → Disjoint C₁ C₂ := by
  intro C₁ hC₁ C₂ hC₂ hne
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  rcases Finset.mem_image.mp hC₁ with ⟨x₁, _, rfl⟩
  rcases Finset.mem_image.mp hC₂ with ⟨x₂, _, rfl⟩
  have h1 := reachSet_eq_of_mem hz₁
  have h2 := reachSet_eq_of_mem hz₂
  exact hne (h1.symm.trans h2)

/-- No edge outside `drop` leaves a connected component inside `allow`. -/
lemma component_no_edge_in_allow {G : Multigraph n m} {drop : Finset (Fin m)}
    {allow : Finset (Fin n)} {C : Finset (Fin n)} (hC : C ∈ G.components drop allow)
    {e : Fin m} (hnd : e ∉ drop) (hu : G.u e ∈ C) (hv : G.v e ∈ allow) :
    G.v e ∈ C := by
  rcases Finset.mem_image.mp hC with ⟨x, _, rfl⟩
  rw [mem_reachSet_iff] at hu ⊢
  refine reachable_trans hu ⟨[e], ?_⟩
  refine ⟨reachSet_subset_allow G drop allow x ((mem_reachSet_iff G drop allow x (G.u e)).mpr hu),
    hnd, incVertex_u G e, ?_⟩
  rw [otherEnd_u]
  exact ⟨rfl, hv⟩

/-- A walk crossing from `S` to `V \ S` must use an edge of `δ_G(S)`. -/
lemma walk_crosses_cut {G : Multigraph n m} {drop : Finset (Fin m)}
    {allow : Finset (Fin n)} {S : Finset (Fin n)} {a b : Fin n} {ws : List (Fin m)}
    (hw : G.IsValidWalk drop allow a b ws) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ e ∈ ws, e ∉ drop ∧ e ∈ G.bd S := by
  induction ws generalizing a with
  | nil =>
      rcases hw with ⟨rfl, _⟩
      exact absurd ha hb
  | cons e es ih =>
      rcases hw with ⟨_, hnd, hinc, hrest⟩
      by_cases hoth : G.otherEnd e a ∈ S
      · obtain ⟨e', he', hnd', hbd'⟩ := ih hrest hoth
        exact ⟨e', List.mem_cons_of_mem e he', hnd', hbd'⟩
      · refine ⟨e, List.mem_cons_self, hnd, ?_⟩
        simp only [Multigraph.bd, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hinc with rfl | rfl
        · left; exact ⟨ha, by simpa [otherEnd_u] using hoth⟩
        · right; exact ⟨ha, by simpa [otherEnd_v] using hoth⟩

/-- Cut characterization of `G - drop` being connected: every nonempty proper shore
has at least one surviving cut edge. -/
theorem isConnectedDrop_iff_cut (G : Multigraph n m) (drop : Finset (Fin m)) :
    G.IsConnectedDrop drop ↔
      ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → (G.bd S \ drop).Nonempty := by
  constructor
  · intro hconn S hSne hSnu
    obtain ⟨a, ha⟩ := hSne
    have hcomp : (Finset.univ \ S).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      apply hSnu
      ext x
      simp only [Finset.mem_univ, iff_true]
      by_contra hx
      have : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      rw [hempty] at this
      exact Finset.notMem_empty x this
    obtain ⟨b, hb⟩ := hcomp
    have hb' : b ∉ S := (Finset.mem_sdiff.mp hb).2
    obtain ⟨ws, hw⟩ := hconn a b
    obtain ⟨e, _, hnd, hbd⟩ := walk_crosses_cut hw ha hb'
    exact ⟨e, Finset.mem_sdiff.mpr ⟨hbd, hnd⟩⟩
  · intro hcut a b
    by_contra hnot
    let S := G.reachSet drop Finset.univ a
    have haS : a ∈ S := reachSet_self_mem (Finset.mem_univ a)
    have hbS : b ∉ S := fun h => hnot ((mem_reachSet_iff G drop Finset.univ a b).mp h)
    have hSne : S.Nonempty := ⟨a, haS⟩
    have hSnu : S ≠ Finset.univ := fun heq => hbS (heq ▸ Finset.mem_univ b)
    obtain ⟨e, he⟩ := hcut S hSne hSnu
    rcases Finset.mem_sdiff.mp he with ⟨hbd, hnd⟩
    simp only [Multigraph.bd, Finset.mem_filter, Finset.mem_univ, true_and] at hbd
    have hScomp : S ∈ G.components drop Finset.univ :=
      Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
    rcases hbd with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact hv (component_no_edge_in_allow hScomp hnd hu (Finset.mem_univ _))
    · have hv' : G.v e ∈ S := hv
      -- Use symmetry of reachability across `e`.
      have hreach : G.Reachable drop Finset.univ a (G.u e) := by
        refine reachable_trans ((mem_reachSet_iff G drop Finset.univ a (G.v e)).mp hv') ?_
        refine ⟨[e], Finset.mem_univ _, hnd, incVertex_v G e, ?_⟩
        rw [otherEnd_v]; exact ⟨rfl, Finset.mem_univ _⟩
      exact hu ((mem_reachSet_iff G drop Finset.univ a (G.u e)).mpr hreach)

/-- Connected + bridgeless is EXACTLY equivalent to every nonempty proper shore
having cut size at least `2`! -/
theorem connected_bridgeless_iff_cut_ge_two (G : Multigraph n m) :
    (G.IsConnected ∧ G.IsBridgeless) ↔
      ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → 2 ≤ (G.bd S).card := by
  constructor
  · rintro ⟨hconn, hnb⟩ S hSne hSnu
    have h1 : (G.bd S).Nonempty := by
      have := (isConnectedDrop_iff_cut G ∅).mp hconn S hSne hSnu
      simpa using this
    by_contra hlt
    push Not at hlt
    have hcard1 : (G.bd S).card = 1 := by
      have hpos := Finset.card_pos.mpr h1
      omega
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard1
    -- Deleting `e` leaves `δ(S) \ {e} = ∅`, so `e` is a bridge.
    have hnotconn : ¬ G.IsConnectedDrop {e} := by
      rw [isConnectedDrop_iff_cut]
      push Not
      exact ⟨S, hSne, hSnu, by rw [he]; simp⟩
    simp only [Multigraph.IsConnectedDrop, not_forall] at hnotconn
    obtain ⟨a, b, hnot⟩ := hnotconn
    exact hnb e ⟨Finset.notMem_empty e, a, b, hconn a b, by simpa using hnot⟩
  · intro hcut
    refine ⟨?_, ?_⟩
    · rw [Multigraph.IsConnected, isConnectedDrop_iff_cut]
      intro S hSne hSnu
      have h2 := hcut S hSne hSnu
      have : (G.bd S).Nonempty := Finset.card_pos.mp (by omega)
      simpa using this
    · intro e ⟨_, a, b, _, hnot⟩
      have hconn_e : G.IsConnectedDrop {e} := by
        rw [isConnectedDrop_iff_cut]
        intro S hSne hSnu
        have h2 := hcut S hSne hSnu
        have hcard : 1 ≤ (G.bd S \ {e}).card := by
          have := Finset.card_sdiff_add_card_inter (G.bd S) {e}
          have hinter : (G.bd S ∩ {e}).card ≤ 1 :=
            (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
          omega
        exact Finset.card_pos.mp (by omega)
      exact hnot (by simpa using hconn_e a b)

/-- Equivalence between `IsPetersenClass` and its cut formulation. -/
theorem petersenClass_iff_cut_ge_two (G : Multigraph n m) :
    G.IsPetersenClass ↔
      G.IsCubic ∧ ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → 2 ≤ (G.bd S).card := by
  simp only [Multigraph.IsPetersenClass, connected_bridgeless_iff_cut_ge_two]

/-- Equivalence between `IsPetersenClass` and computable `isPetersenClassComp`. -/
theorem isPetersenClassComp_eq_true_iff (G : Multigraph n m) :
    G.isPetersenClassComp = true ↔ G.IsPetersenClass := by
  simp only [Multigraph.isPetersenClassComp, Bool.and_eq_true, decide_eq_true_eq,
    Multigraph.IsPetersenClass, Multigraph.IsConnected, Multigraph.IsConnectedDrop,
    Multigraph.IsBridgeless, Multigraph.IsBridgelessDrop, Multigraph.IsBridgeDrop,
    mem_reachSet_iff]
  constructor
  · rintro ⟨⟨hcub, hconn⟩, hnb⟩
    refine ⟨hcub, hconn, fun e ⟨_, a, b, _, hnot⟩ => ?_⟩
    have : insert e (∅ : Finset (Fin m)) = {e} := by simp
    rw [this] at hnot
    exact hnot (hnb e a b)
  · rintro ⟨hcub, hconn, hnb⟩
    refine ⟨⟨hcub, hconn⟩, fun e a b => ?_⟩
    by_contra hnot
    have : insert e (∅ : Finset (Fin m)) = {e} := by simp
    exact hnb e ⟨Finset.notMem_empty e, a, b, hconn a b, by rw [this]; exact hnot⟩

/-- In a connected bridgeless cubic multigraph, every odd vertex set has cut size at least `3`! -/
theorem petersenClass_odd_cut_ge_three {G : Multigraph n m}
    (hG : G.IsPetersenClass) {S : Finset (Fin n)} (hodd : Odd S.card) :
    3 ≤ (G.bd S).card := by
  have hne : S.Nonempty := by
    rcases hodd with ⟨k, hk⟩
    exact Finset.card_pos.mp (by omega)
  have hnu : S ≠ Finset.univ := by
    intro heq
    have ⟨_, heven⟩ := cubic_edge_count hG.1
    rw [heq, Finset.card_univ, Fintype.card_fin] at hodd
    rcases heven with ⟨a, ha⟩
    rcases hodd with ⟨b, hb⟩
    omega
  have h2 := ((petersenClass_iff_cut_ge_two G).mp hG).2 S hne hnu
  have hpar := cubic_cut_parity hG.1 S
  rcases hodd with ⟨k, hk⟩
  omega

/-! ### Matching Cut Parity -/

/-- Exact handshaking identity for a perfect matching `M` on any vertex set `S`:
`|S| = 2 |M ∩ E(G[S])| + |M ∩ δ_G(S)|`. -/
theorem perfectMatching_cut_identity {G : Multigraph n m} {M : Finset (Fin m)}
    (hM : G.IsPerfectMatching M) (S : Finset (Fin n)) :
    S.card = 2 * (M ∩ G.internalEdges S).card + (M ∩ G.bd S).card := by
  have h1 : S.card = ∑ e ∈ M, (S.filter (fun x => G.incVertex e x)).card := by
    calc S.card = ∑ _x ∈ S, 1 := by simp
      _ = ∑ x ∈ S, (M.filter (fun e => G.incVertex e x)).card :=
          Finset.sum_congr rfl fun x _ => (hM x).symm
      _ = ∑ x ∈ S, ∑ e ∈ M, if G.incVertex e x then 1 else 0 :=
          Finset.sum_congr rfl fun x _ => Finset.card_filter _ _
      _ = ∑ e ∈ M, ∑ x ∈ S, if G.incVertex e x then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ M, (S.filter (fun x => G.incVertex e x)).card :=
          Finset.sum_congr rfl fun e _ => (Finset.card_filter _ _).symm
  rw [h1]
  calc ∑ e ∈ M, (S.filter (fun x => G.incVertex e x)).card
      = ∑ e ∈ M, ((if e ∈ G.internalEdges S then 2 else 0) + (if e ∈ G.bd S then 1 else 0)) :=
        Finset.sum_congr rfl fun e _ => edge_endpoint_count_in G S e
    _ = (∑ e ∈ M, if e ∈ G.internalEdges S then 2 else 0) +
        (∑ e ∈ M, if e ∈ G.bd S then 1 else 0) := Finset.sum_add_distrib
    _ = 2 * (M ∩ G.internalEdges S).card + (M ∩ G.bd S).card := by
        simp [Finset.sum_ite_mem, mul_comm]

/-- Parity of a perfect matching across any cut: `|M ∩ δ(S)| ≡ |S| (mod 2)`. -/
theorem perfectMatching_cut_parity {G : Multigraph n m} {M : Finset (Fin m)}
    (hM : G.IsPerfectMatching M) (S : Finset (Fin n)) :
    (M ∩ G.bd S).card % 2 = S.card % 2 := by
  have h := perfectMatching_cut_identity hM S
  omega

/-- Across any 2-edge cut in a cubic multigraph, every perfect matching uses 0 or 2 edges. -/
theorem perfectMatching_two_cut {G : Multigraph n m} (hcub : G.IsCubic)
    {M : Finset (Fin m)} (hM : G.IsPerfectMatching M) {S : Finset (Fin n)}
    (h2 : (G.bd S).card = 2) :
    (M ∩ G.bd S).card = 0 ∨ (M ∩ G.bd S).card = 2 := by
  have hle : (M ∩ G.bd S).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans h2.le
  have hpar := perfectMatching_cut_parity hM S
  have hpar2 := cubic_cut_parity hcub S
  omega

/-- Across any 3-edge cut in a cubic multigraph, every perfect matching uses 1 or 3 edges. -/
theorem perfectMatching_three_cut {G : Multigraph n m} (hcub : G.IsCubic)
    {M : Finset (Fin m)} (hM : G.IsPerfectMatching M) {S : Finset (Fin n)}
    (h3 : (G.bd S).card = 3) :
    (M ∩ G.bd S).card = 1 ∨ (M ∩ G.bd S).card = 3 := by
  have hle : (M ∩ G.bd S).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_right).trans h3.le
  have hpar := perfectMatching_cut_parity hM S
  have hpar2 := cubic_cut_parity hcub S
  omega

/-- `Compatible` is symmetric. -/
lemma compatible_symm {α : Type*} [DecidableEq α] {S T : Finset α} :
    Compatible S T ↔ Compatible T S := by
  simp only [Compatible, disjoint_comm]
  tauto

/-- `Crosses` is strictly the negation of `Compatible`! -/
lemma crosses_iff_not_compatible {α : Type*} [DecidableEq α] {S T : Finset α} :
    Crosses S T ↔ ¬ Compatible S T := by
  simp only [Crosses, Compatible, Finset.nonempty_iff_ne_empty, Finset.disjoint_iff_inter_eq_empty,
    ne_eq, Finset.sdiff_eq_empty_iff_subset, not_or]

end MultigraphBasics

end PetersenNC
