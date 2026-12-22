module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-!
# PetersenNC.Defs

Pure mathematical definitions for the Lean 4 formalization of
*Deterministic NC Perfect Matching and Well-Spread Perfect Matchings
in Bridgeless Cubic Multigraphs* (`deterministic-nc-petersen-bridgeless-cubic`).

This module imports ONLY Mathlib (zero proof-module imports), maintaining
the pure specification firewall for `PetersenNC.SpecGate`.
-/

namespace PetersenNC

open scoped BigOperators

/-! ### Labelled Loopless Multigraphs -/

/-- A labelled loopless undirected multigraph on vertex set `Fin n` with `m`
distinctly labelled edges `Fin m`. Parallel edges are explicitly permitted via
distinct edge labels sharing the same pair of endpoints. -/
structure Multigraph (n m : ℕ) where
  u : Fin m → Fin n
  v : Fin m → Fin n
  loopless : ∀ e : Fin m, u e ≠ v e

namespace Multigraph

variable {n m : ℕ}

/-- Whether edge `e` is incident to vertex `x`. -/
def incVertex (G : Multigraph n m) (e : Fin m) (x : Fin n) : Prop :=
  G.u e = x ∨ G.v e = x

instance instDecidableIncVertex (G : Multigraph n m) (e : Fin m) (x : Fin n) :
    Decidable (G.incVertex e x) :=
  inferInstanceAs (Decidable (G.u e = x ∨ G.v e = x))

/-- The opposite endpoint of edge `e` from `x` (when `G.incVertex e x`). -/
def otherEnd (G : Multigraph n m) (e : Fin m) (x : Fin n) : Fin n :=
  if G.u e = x then G.v e else G.u e

/-- Whether edge `e` joins vertices `x` and `y` (in either orientation). -/
def joins (G : Multigraph n m) (e : Fin m) (x y : Fin n) : Prop :=
  (G.u e = x ∧ G.v e = y) ∨ (G.u e = y ∧ G.v e = x)

instance instDecidableJoins (G : Multigraph n m) (e : Fin m) (x y : Fin n) :
    Decidable (G.joins e x y) :=
  inferInstanceAs (Decidable ((G.u e = x ∧ G.v e = y) ∨ (G.u e = y ∧ G.v e = x)))

/-- Set of edges incident to vertex `x`. -/
def incEdges (G : Multigraph n m) (x : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun e => G.incVertex e x)

/-- Degree of vertex `x` (counting edge multiplicity). -/
def deg (G : Multigraph n m) (x : Fin n) : ℕ :=
  (G.incEdges x).card

/-- Cut `δ_G(S)`: edges with strictly one endpoint in `S`. -/
def bd (G : Multigraph n m) (S : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter (fun e => (G.u e ∈ S ∧ G.v e ∉ S) ∨ (G.v e ∈ S ∧ G.u e ∉ S))

/-- Edges with both endpoints inside `S`. -/
def internalEdges (G : Multigraph n m) (S : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter (fun e => G.u e ∈ S ∧ G.v e ∈ S)

/-- Edges with one endpoint in `A` and the other in `B`. -/
def edgesBetween (G : Multigraph n m) (A B : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter (fun e => (G.u e ∈ A ∧ G.v e ∈ B) ∨ (G.v e ∈ A ∧ G.u e ∈ B))

/-- Closed neighborhood `N_G[S]` of vertex set `S`. -/
def closedNbhd (G : Multigraph n m) (S : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun x => x ∈ S ∨ ∃ e : Fin m, G.incVertex e x ∧ G.otherEnd e x ∈ S)

/-- A multigraph is cubic when every vertex has degree 3. -/
def IsCubic (G : Multigraph n m) : Prop :=
  ∀ x : Fin n, G.deg x = 3

instance instDecidableIsCubic (G : Multigraph n m) : Decidable G.IsCubic :=
  inferInstanceAs (Decidable (∀ x : Fin n, G.deg x = 3))

/-- A multigraph is subcubic when every vertex has degree at most 3. -/
def IsSubcubic (G : Multigraph n m) : Prop :=
  ∀ x : Fin n, G.deg x ≤ 3

/-- A multigraph is simple when no two distinct edge labels share the same pair of endpoints. -/
def IsSimple (G : Multigraph n m) : Prop :=
  ∀ e₁ e₂ : Fin m, e₁ ≠ e₂ → ¬ ((G.u e₁ = G.u e₂ ∧ G.v e₁ = G.v e₂) ∨
    (G.u e₁ = G.v e₂ ∧ G.v e₁ = G.u e₂))

/-- Adjacency predicate in `G` (avoiding dropped edge set `drop`). -/
def AdjDrop (G : Multigraph n m) (drop : Finset (Fin m)) (x y : Fin n) : Prop :=
  ∃ e : Fin m, e ∉ drop ∧ G.joins e x y

instance instDecidableAdjDrop (G : Multigraph n m) (drop : Finset (Fin m)) (x y : Fin n) :
    Decidable (G.AdjDrop drop x y) :=
  inferInstanceAs (Decidable (∃ e : Fin m, e ∉ drop ∧ G.joins e x y))

/-- A multigraph is triangle-free when no three distinct vertices are pairwise adjacent. -/
def IsTriangleFree (G : Multigraph n m) : Prop :=
  ∀ a b c : Fin n, G.AdjDrop ∅ a b → G.AdjDrop ∅ b c → ¬ G.AdjDrop ∅ a c

/-! ### Walks, Computable BFS Reachability, Connectivity & Bridges -/

/-- Valid edge-labelled walk from `a` to `b` avoiding edge set `drop` and staying
inside vertex set `allow`. -/
def IsValidWalk (G : Multigraph n m) (drop : Finset (Fin m))
    (allow : Finset (Fin n)) : Fin n → Fin n → List (Fin m) → Prop
  | a, b, [] => a = b ∧ a ∈ allow
  | a, b, e :: es =>
      a ∈ allow ∧ e ∉ drop ∧ G.incVertex e a ∧
      IsValidWalk G drop allow (G.otherEnd e a) b es

instance instDecidableIsValidWalk (G : Multigraph n m) (drop : Finset (Fin m))
    (allow : Finset (Fin n)) (a b : Fin n) (ws : List (Fin m)) :
    Decidable (G.IsValidWalk drop allow a b ws) := by
  induction ws generalizing a with
  | nil =>
      dsimp [IsValidWalk]
      exact inferInstance
  | cons e es ih =>
      dsimp [IsValidWalk]
      haveI := ih (G.otherEnd e a)
      exact inferInstance

/-- Walk reachability between `a` and `b` in `G[allow] - drop`. -/
def Reachable (G : Multigraph n m) (drop : Finset (Fin m))
    (allow : Finset (Fin n)) (a b : Fin n) : Prop :=
  ∃ ws : List (Fin m), G.IsValidWalk drop allow a b ws

/-- One computable BFS expansion step inside `allow` avoiding `drop`. -/
def bfsStep (G : Multigraph n m) (drop : Finset (Fin m))
    (allow : Finset (Fin n)) (S : Finset (Fin n)) : Finset (Fin n) :=
  allow.filter (fun y => y ∈ S ∨ ∃ e : Fin m, e ∉ drop ∧ G.incVertex e y ∧ G.otherEnd e y ∈ S)

/-- Computable `r`-step BFS ball around `S` in `G[allow] - drop`. -/
def bfsBall (G : Multigraph n m) (drop : Finset (Fin m))
    (allow : Finset (Fin n)) (r : ℕ) (S : Finset (Fin n)) : Finset (Fin n) :=
  (G.bfsStep drop allow)^[r] (S ∩ allow)

/-- Computable connected component of `x` in `G[allow] - drop`. -/
def reachSet (G : Multigraph n m) (drop : Finset (Fin m))
    (allow : Finset (Fin n)) (x : Fin n) : Finset (Fin n) :=
  G.bfsBall drop allow n {x}

/-- Computable family of connected components of `G[allow] - drop`. -/
def components (G : Multigraph n m) (drop : Finset (Fin m))
    (allow : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  allow.image (G.reachSet drop allow)

/-- Computable count of odd-order connected components of `G - S` (where `S` is deleted). -/
def oddCompCount (G : Multigraph n m) (S : Finset (Fin n)) : ℕ :=
  ((G.components ∅ (Finset.univ \ S)).filter (fun C => Odd C.card)).card

/-- `G - drop` is connected (all vertices mutually reachable). -/
def IsConnectedDrop (G : Multigraph n m) (drop : Finset (Fin m)) : Prop :=
  ∀ a b : Fin n, G.Reachable drop Finset.univ a b

/-- `G` is connected. -/
def IsConnected (G : Multigraph n m) : Prop :=
  G.IsConnectedDrop ∅

/-- Edge `e` is a bridge of `G - drop` if removing `e` disconnects some previously
connected pair of vertices. -/
def IsBridgeDrop (G : Multigraph n m) (drop : Finset (Fin m)) (e : Fin m) : Prop :=
  e ∉ drop ∧ ∃ a b : Fin n,
    G.Reachable drop Finset.univ a b ∧ ¬ G.Reachable (insert e drop) Finset.univ a b

/-- Edge `e` is a bridge of `G`. -/
def IsBridge (G : Multigraph n m) (e : Fin m) : Prop :=
  G.IsBridgeDrop ∅ e

/-- `G - drop` is bridgeless. -/
def IsBridgelessDrop (G : Multigraph n m) (drop : Finset (Fin m)) : Prop :=
  ∀ e : Fin m, ¬ G.IsBridgeDrop drop e

/-- `G` is bridgeless. -/
def IsBridgeless (G : Multigraph n m) : Prop :=
  G.IsBridgelessDrop ∅

/-- Connected bridgeless loopless cubic multigraph (the input class of Theorem 1). -/
def IsPetersenClass (G : Multigraph n m) : Prop :=
  G.IsCubic ∧ G.IsConnected ∧ G.IsBridgeless

/-- Computable boolean test for `IsPetersenClass` (proved equivalent to `IsPetersenClass`
in `PetersenNC.Basic`). -/
def isPetersenClassComp (G : Multigraph n m) : Bool :=
  decide G.IsCubic &&
  decide (∀ a b : Fin n, b ∈ G.reachSet ∅ Finset.univ a) &&
  decide (∀ e : Fin m, ∀ a b : Fin n, b ∈ G.reachSet {e} Finset.univ a)

/-! ### Matchings & Well-Spread Perfect Matchings (WSPM) -/

/-- Edge subset `M` is a matching in `G` (every vertex has degree at most 1 in `M`). -/
def IsMatching (G : Multigraph n m) (M : Finset (Fin m)) : Prop :=
  ∀ x : Fin n, (M.filter (fun e => G.incVertex e x)).card ≤ 1

instance instDecidableIsMatching (G : Multigraph n m) (M : Finset (Fin m)) :
    Decidable (G.IsMatching M) :=
  inferInstanceAs (Decidable (∀ x : Fin n, (M.filter (fun e => G.incVertex e x)).card ≤ 1))

/-- Edge subset `M` is a perfect matching on vertex set `S` (all edges of `M` lie
inside `S` and every vertex of `S` has degree exactly 1 in `M`). -/
def IsPerfectMatchingOn (G : Multigraph n m) (S : Finset (Fin n)) (M : Finset (Fin m)) : Prop :=
  (∀ e ∈ M, G.u e ∈ S ∧ G.v e ∈ S) ∧
  ∀ x ∈ S, (M.filter (fun e => G.incVertex e x)).card = 1

instance instDecidableIsPerfectMatchingOn (G : Multigraph n m) (S : Finset (Fin n))
    (M : Finset (Fin m)) : Decidable (G.IsPerfectMatchingOn S M) :=
  inferInstanceAs (Decidable ((∀ e ∈ M, G.u e ∈ S ∧ G.v e ∈ S) ∧
    ∀ x ∈ S, (M.filter (fun e => G.incVertex e x)).card = 1))

/-- Edge subset `M` is a perfect matching of `G`. -/
def IsPerfectMatching (G : Multigraph n m) (M : Finset (Fin m)) : Prop :=
  ∀ x : Fin n, (M.filter (fun e => G.incVertex e x)).card = 1

instance instDecidableIsPerfectMatching (G : Multigraph n m) (M : Finset (Fin m)) :
    Decidable (G.IsPerfectMatching M) :=
  inferInstanceAs (Decidable (∀ x : Fin n, (M.filter (fun e => G.incVertex e x)).card = 1))

/-- Well-spread perfect matching (WSPM): a perfect matching meeting every
3-edge cut of `G` in strictly one edge. -/
def IsWSPM (G : Multigraph n m) (M : Finset (Fin m)) : Prop :=
  G.IsPerfectMatching M ∧
  ∀ S : Finset (Fin n), (G.bd S).card = 3 → (M ∩ G.bd S).card = 1

instance instDecidableIsWSPM (G : Multigraph n m) (M : Finset (Fin m)) :
    Decidable (G.IsWSPM M) :=
  inferInstanceAs (Decidable (G.IsPerfectMatching M ∧
    ∀ S : Finset (Fin n), (G.bd S).card = 3 → (M ∩ G.bd S).card = 1))

/-! ### Simple Cycles and Alternating Halves -/

/-- A simple cycle in `G` given by a list of distinct vertices `vs` (`length ≥ 2`) and
distinct edge labels `es` (`es.length = vs.length`) where `es[i]` joins `vs[i]` to
`vs[(i + 1) % ℓ]`. Note: `ℓ = 2` corresponds to a parallel pair of edges. -/
def IsSimpleCycle (G : Multigraph n m) (vs : List (Fin n)) (es : List (Fin m)) : Prop :=
  2 ≤ vs.length ∧
  es.length = vs.length ∧
  vs.Nodup ∧
  es.Nodup ∧
  ∀ (i : ℕ) (hi : i < vs.length) (hie : i < es.length),
    G.joins (es.get ⟨i, hie⟩) (vs.get ⟨i, hi⟩)
      (vs.get ⟨(i + 1) % vs.length, Nat.mod_lt _ (by omega)⟩)

/-- A simple even cycle of length `ℓ ≥ 4` (Section 1.3). -/
def IsSimpleEvenCycle (G : Multigraph n m) (vs : List (Fin n)) (es : List (Fin m)) : Prop :=
  G.IsSimpleCycle vs es ∧ 4 ≤ vs.length ∧ Even vs.length

/-- Alternating half of an edge list: indices with parity `parity` (`false` = even, `true` = odd). -/
def altHalf (es : List (Fin m)) (parity : Bool) : Finset (Fin m) :=
  (es.zipIdx.filter (fun p => (p.2 % 2 == 1) == parity)).map Prod.fst |>.toFinset

/-- Cut sum `∑_{e ∈ δ_G(S)} x e` of an integer edge vector. -/
def cutSumZ (G : Multigraph n m) (S : Finset (Fin n)) (x : Fin m → ℤ) : ℤ :=
  ∑ e ∈ G.bd S, x e

/-- Cut sum `∑_{e ∈ δ_G(S)} x e` of a rational edge vector. -/
def cutSumQ (G : Multigraph n m) (S : Finset (Fin n)) (x : Fin m → ℚ) : ℚ :=
  ∑ e ∈ G.bd S, x e

end Multigraph

/-! ### Laminar & Crossing Set Relations -/

/-- Two finite sets are compatible (non-crossing) if disjoint or nested. -/
def Compatible {α : Type*} [DecidableEq α] (S T : Finset α) : Prop :=
  Disjoint S T ∨ S ⊆ T ∨ T ⊆ S

instance instDecidableCompatible {α : Type*} [DecidableEq α] (S T : Finset α) :
    Decidable (Compatible S T) :=
  inferInstanceAs (Decidable (Disjoint S T ∨ S ⊆ T ∨ T ⊆ S))

/-- Two finite sets cross when their intersection and both differences are nonempty. -/
def Crosses {α : Type*} [DecidableEq α] (S T : Finset α) : Prop :=
  (S ∩ T).Nonempty ∧ (S \ T).Nonempty ∧ (T \ S).Nonempty

instance instDecidableCrosses {α : Type*} [DecidableEq α] (S T : Finset α) :
    Decidable (Crosses S T) :=
  inferInstanceAs (Decidable ((S ∩ T).Nonempty ∧ (S \ T).Nonempty ∧ (T \ S).Nonempty))

/-- A family of finite sets is laminar when every pair is compatible. -/
def IsLaminar {α : Type*} [DecidableEq α] (L : Finset (Finset α)) : Prop :=
  ∀ S ∈ L, ∀ T ∈ L, Compatible S T

/-! ### Fixed Manuscript Parameters (Section 1.2 & Section 1.4) -/

/-- `L = 256 h`. -/
def L_param (h : ℕ) : ℕ := 256 * h

/-- `k = h⁴`. -/
def k_param (h : ℕ) : ℕ := h ^ 4

/-- `K = k (L + 2)`. -/
def K_param (h : ℕ) : ℕ := k_param h * (L_param h + 2)

/-- `P = 8 K`. -/
def P_param (h : ℕ) : ℕ := 8 * K_param h

/-- `R = 100 k² (L + 2)`. -/
def R_param (h : ℕ) : ℕ := 100 * (k_param h) ^ 2 * (L_param h + 2)

/-- Constant port bound `b₀ = 128`. -/
def b0_param : ℕ := 128

/-- Upper bound `Q(b₀) = ∑_{b=1}^{b₀} 2^{2^b} b^b 2^{b^b}` on shore signatures. -/
def Q_bound (b0 : ℕ) : ℕ :=
  ∑ b ∈ Finset.Icc 1 b0, 2 ^ (2 ^ b) * b ^ b * 2 ^ (b ^ b)

/-- Common footprint bound `b_* = 4 (P + L + L (R + 1)²)`. -/
def b_star (h : ℕ) : ℕ :=
  4 * (P_param h + L_param h + L_param h * (R_param h + 1) ^ 2)

end PetersenNC
