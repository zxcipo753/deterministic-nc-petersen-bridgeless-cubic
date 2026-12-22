module

public import PetersenNC.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Data.Finset.SymmDiff

@[expose] public section

/-!
# PetersenNC.SpecDefs

Pure specification-layer definitions for `PetersenNC.SpecGate`.
Imports ONLY `PetersenNC.Defs` and Mathlib — ZERO proof modules — enforcing an
airtight pure-specification import firewall.
-/

namespace PetersenNC.SpecDefs

open scoped BigOperators
open Multigraph

/-! ### 1. Induced Cuts, Expanders, Girth & Witness Predicates (Section 2) -/

/-- Induced cut `δ_H S = G.bd S ∩ G.internalEdges H`. -/
def specInducedCut {n m : ℕ} (G : Multigraph n m) (H S : Finset (Fin n)) : Finset (Fin m) :=
  G.bd S ∩ G.internalEdges H

/-- Section 2.1 (`eq:exp`): `H` is a `1/k`-expander piece. -/
def SpecIsExpanderPiece {n m : ℕ} (G : Multigraph n m) (k : ℕ) (H : Finset (Fin n)) : Prop :=
  ∀ S ⊆ H, min S.card (H \ S).card ≤ k * (specInducedCut G H S).card

/-- Induced subgraph `G[V]` has no parallel edges and no triangles. -/
def SpecIsSimpleTriangleFreeOn {n m : ℕ} (G : Multigraph n m) (V : Finset (Fin n)) : Prop :=
  (∀ e₁ ∈ G.internalEdges V, ∀ e₂ ∈ G.internalEdges V,
    ((G.u e₁ = G.u e₂ ∧ G.v e₁ = G.v e₂) ∨ (G.u e₁ = G.v e₂ ∧ G.v e₁ = G.u e₂)) → e₁ = e₂) ∧
  (∀ e₁ ∈ G.internalEdges V, ∀ e₂ ∈ G.internalEdges V, ∀ e₃ ∈ G.internalEdges V,
    ∀ a b c : Fin n, a ≠ b → b ≠ c → a ≠ c →
    G.joins e₁ a b → G.joins e₂ b c → G.joins e₃ c a → False)

/-- Induced subgraph `G[V]` has no simple even cycle of length `≤ L`. -/
def SpecHasNoShortEvenCycleOn {n m : ℕ} (G : Multigraph n m) (V : Finset (Fin n)) (L : ℕ) : Prop :=
  ∀ (vs : List (Fin n)) (es : List (Fin m)),
    (∀ v ∈ vs, v ∈ V) →
    G.IsSimpleEvenCycle vs es →
    es.length > L

/-- Admissible witness `X ⊆ H` for alternating half `F` under the dual size/root rule. -/
def SpecIsAdmissibleWitness {n m : ℕ} (G : Multigraph n m) (H : Finset (Fin n))
    (K : ℕ) (root : Fin n) (F : Finset (Fin m)) (X : Finset (Fin n)) : Prop :=
  X ⊆ H ∧
  (specInducedCut G H X ∩ F).Nonempty ∧
  (specInducedCut G H X \ F).card ≤ 1 ∧
  (if 4 * K < H.card then X.card ≤ K else root ∉ X)

/-- Chosen minimal witness `X` minimizing `(|δ_H X \ F|, |X|)` lexicographically. -/
def SpecIsChosenWitness {n m : ℕ} (G : Multigraph n m) (H : Finset (Fin n))
    (K : ℕ) (root : Fin n) (F : Finset (Fin m)) (X : Finset (Fin n)) : Prop :=
  SpecIsAdmissibleWitness G H K root F X ∧
  ∀ X', SpecIsAdmissibleWitness G H K root F X' →
    (specInducedCut G H X \ F).card < (specInducedCut G H X' \ F).card ∨
    ((specInducedCut G H X \ F).card = (specInducedCut G H X' \ F).card ∧ X.card ≤ X'.card)

/-- Short exterior path (chord or 2-edge ear) on a cycle `(vs, es)` in `G[W]`. -/
structure SpecShortExtPath {n m : ℕ} (G : Multigraph n m) (W : Finset (Fin n))
    (vs : List (Fin n)) (es : List (Fin m)) where
  ia : Fin vs.length
  ib : Fin vs.length
  hne : ia ≠ ib
  extVert : Option (Fin n)
  edges : List (Fin m)
  hspec :
    match extVert with
    | none => ∃ e, edges = [e] ∧ e ∉ es ∧ G.joins e (vs.get ia) (vs.get ib)
    | some u => ∃ e₁ e₂, edges = [e₁, e₂] ∧ e₁ ≠ e₂ ∧ u ∈ W ∧ u ∉ vs ∧
        G.joins e₁ (vs.get ia) u ∧ G.joins e₂ u (vs.get ib)

/-! ### 2. Shore Port Numberings & Signatures (Section 1.2) -/

/-- A numbering of the `b` cut edges leaving shore `X`. -/
structure SpecPortNumbering {n m : ℕ} (G : Multigraph n m) (X : Finset (Fin n)) (b : ℕ) where
  ports : Fin b → Fin m
  inj : Function.Injective ports
  image_eq : Finset.univ.image ports = G.bd X

/-- Inside endpoint (`∈ X`) of port `i`. -/
def SpecPortNumbering.insideEnd {n m b : ℕ} {G : Multigraph n m} {X : Finset (Fin n)}
    (pn : SpecPortNumbering G X b) (i : Fin b) : Fin n :=
  if G.u (pn.ports i) ∈ X then G.u (pn.ports i) else G.v (pn.ports i)

/-- Outside endpoint (`∉ X`) of port `i`. -/
def SpecPortNumbering.outsideEnd {n m b : ℕ} {G : Multigraph n m} {X : Finset (Fin n)}
    (pn : SpecPortNumbering G X b) (i : Fin b) : Fin n :=
  if G.u (pn.ports i) ∈ X then G.v (pn.ports i) else G.u (pn.ports i)

/-- Canonical least-port connectivity partition of `Fin b` in `G[X] - drop` (classical spec). -/
noncomputable def specPortPartition {n m b : ℕ} (G : Multigraph n m) (X : Finset (Fin n))
    (pn : SpecPortNumbering G X b) (drop : Finset (Fin m)) (i : Fin b) : Fin b := by
  classical
  let S := Finset.univ.filter (fun j : Fin b => G.Reachable drop X (pn.insideEnd i) (pn.insideEnd j))
  exact if hne : S.Nonempty then S.min' hne else i

/-- Usable port subsets `ℳ_X` of a shore `(X, pn)`. -/
noncomputable def specUsablePortSets {n m b : ℕ} (G : Multigraph n m) (X : Finset (Fin n))
    (pn : SpecPortNumbering G X b) : Finset (Finset (Fin b)) := by
  classical
  exact Finset.univ.filter fun P : Finset (Fin b) =>
    (P.image pn.insideEnd).card = P.card ∧
    ∃ M : Finset (Fin m), G.IsPerfectMatchingOn (X \ P.image pn.insideEnd) M

/-- Single-internal-edge deletion partitions `𝒟_X`. -/
noncomputable def specDeletionPartitions {n m b : ℕ} (G : Multigraph n m) (X : Finset (Fin n))
    (pn : SpecPortNumbering G X b) : Finset (Fin b → Fin b) := by
  classical
  exact (G.internalEdges X).image fun f => specPortPartition G X pn {f}

/-- Full `b`-port boundary signature type `(ℳ_X, π_X, 𝒟_X)`. -/
abbrev SpecShoreSignature (b : ℕ) :=
  Finset (Finset (Fin b)) × (Fin b → Fin b) × Finset (Fin b → Fin b)

/-- Full boundary signature `(ℳ_X, π_X, 𝒟_X)` of shore `(X, pn)`. -/
noncomputable def specShoreSignature {n m b : ℕ} (G : Multigraph n m) (X : Finset (Fin n))
    (pn : SpecPortNumbering G X b) : SpecShoreSignature b :=
  (specUsablePortSets G X pn, specPortPartition G X pn ∅, specDeletionPartitions G X pn)

lemma specPort_mem_bd {n m b : ℕ} {G : Multigraph n m} {X : Finset (Fin n)}
    (pn : SpecPortNumbering G X b) (i : Fin b) : pn.ports i ∈ G.bd X := by
  rw [← pn.image_eq]
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

lemma specPort_insideEnd_mem {n m b : ℕ} {G : Multigraph n m} {X : Finset (Fin n)}
    (pn : SpecPortNumbering G X b) (i : Fin b) : pn.insideEnd i ∈ X := by
  have hbd := (Finset.mem_filter.mp (specPort_mem_bd pn i)).2
  dsimp only [SpecPortNumbering.insideEnd]
  split_ifs with hu
  · exact hu
  · rcases hbd with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact absurd h1 hu
    · exact h2

lemma specPort_outsideEnd_not_mem {n m b : ℕ} {G : Multigraph n m} {X : Finset (Fin n)}
    (pn : SpecPortNumbering G X b) (i : Fin b) : pn.outsideEnd i ∉ X := by
  have hbd := (Finset.mem_filter.mp (specPort_mem_bd pn i)).2
  dsimp only [SpecPortNumbering.outsideEnd]
  split_ifs with hu
  · rcases hbd with ⟨_, h2⟩ | ⟨_, h1⟩
    · exact h2
    · exact absurd hu h1
  · exact hu

/-- Exterior edge index of `e ∈ G.internalEdges (univ \ X)` inside `specSubstituteShore`. -/
noncomputable def specSubstExtEdge {n m : ℕ} (G : Multigraph n m)
    (X Y : Finset (Fin n)) (b : ℕ)
    (e : {e : Fin m // e ∈ G.internalEdges (Finset.univ \ X)}) :
    Fin ((G.internalEdges (Finset.univ \ X)).card + b + (G.internalEdges Y).card) :=
  let extE := G.internalEdges (Finset.univ \ X)
  let eExt : Fin extE.card ≃ {e : Fin m // e ∈ extE} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe extE)).symm
  ⟨(eExt.symm e).val, Nat.lt_of_lt_of_le (eExt.symm e).isLt
    (Nat.le_trans (Nat.le_add_right _ b) (Nat.le_add_right _ _))⟩

/-- Port edge index corresponding to port `i : Fin b` inside `specSubstituteShore`. -/
def specSubstPortEdge {n m b : ℕ} (G : Multigraph n m)
    (X Y : Finset (Fin n)) (i : Fin b) :
    Fin ((G.internalEdges (Finset.univ \ X)).card + b + (G.internalEdges Y).card) :=
  ⟨(G.internalEdges (Finset.univ \ X)).card + i.val, by omega⟩

/-- Explicit edge-tagged multigraph obtained by substituting a fresh copy of `G[Y]`
(with port numbering `pnY`) in place of `G[X]` (with port numbering `pnX`). -/
noncomputable def specSubstituteShore {n m b : ℕ} (G : Multigraph n m)
    (X : Finset (Fin n)) (pnX : SpecPortNumbering G X b)
    (Y : Finset (Fin n)) (pnY : SpecPortNumbering G Y b) :
    Multigraph ((Finset.univ \ X).card + Y.card)
      ((G.internalEdges (Finset.univ \ X)).card + b + (G.internalEdges Y).card) :=
  let outSet := Finset.univ \ X
  let extE := G.internalEdges outSet
  let intYE := G.internalEdges Y
  let eOut : Fin outSet.card ≃ {v : Fin n // v ∈ outSet} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe outSet)).symm
  let eY : Fin Y.card ≃ {v : Fin n // v ∈ Y} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Y)).symm
  let eExt : Fin extE.card ≃ {e : Fin m // e ∈ extE} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe extE)).symm
  let eIntY : Fin intYE.card ≃ {e : Fin m // e ∈ intYE} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe intYE)).symm
  let inOut : {v : Fin n // v ∈ outSet} → Fin (outSet.card + Y.card) :=
    fun v => Fin.castAdd Y.card (eOut.symm v)
  let inY : {v : Fin n // v ∈ Y} → Fin (outSet.card + Y.card) :=
    fun v => Fin.natAdd outSet.card (eY.symm v)
  let mkU : Fin (extE.card + b + intYE.card) → Fin (outSet.card + Y.card) := fun e =>
    if h1 : e.val < extE.card then
      let orig := (eExt ⟨e.val, h1⟩).val
      inOut ⟨G.u orig, (Finset.mem_filter.mp (eExt ⟨e.val, h1⟩).property).2.1⟩
    else if h2 : e.val < extE.card + b then
      let i : Fin b := ⟨e.val - extE.card, by omega⟩
      inOut ⟨pnX.outsideEnd i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, specPort_outsideEnd_not_mem pnX i⟩⟩
    else
      let orig := (eIntY ⟨e.val - (extE.card + b), by omega⟩).val
      inY ⟨G.u orig, (Finset.mem_filter.mp (eIntY ⟨e.val - (extE.card + b), by omega⟩).property).2.1⟩
  let mkV : Fin (extE.card + b + intYE.card) → Fin (outSet.card + Y.card) := fun e =>
    if h1 : e.val < extE.card then
      let orig := (eExt ⟨e.val, h1⟩).val
      inOut ⟨G.v orig, (Finset.mem_filter.mp (eExt ⟨e.val, h1⟩).property).2.2⟩
    else if h2 : e.val < extE.card + b then
      let i : Fin b := ⟨e.val - extE.card, by omega⟩
      inY ⟨pnY.insideEnd i, specPort_insideEnd_mem pnY i⟩
    else
      let orig := (eIntY ⟨e.val - (extE.card + b), by omega⟩).val
      inY ⟨G.v orig, (Finset.mem_filter.mp (eIntY ⟨e.val - (extE.card + b), by omega⟩).property).2.2⟩
  { u := mkU
    v := mkV
    loopless := fun e heq => by
      dsimp only [mkU, mkV] at heq
      split_ifs at heq with h1 h2
      · have hval := congrArg Fin.val heq
        simp only [inOut, Fin.val_castAdd] at hval
        have hsub := eOut.symm.injective (Fin.ext hval)
        exact G.loopless (eExt ⟨e.val, h1⟩).val (congrArg Subtype.val hsub)
      · have hval := congrArg Fin.val heq
        simp only [inOut, inY, Fin.val_castAdd, Fin.val_natAdd] at hval
        omega
      · have hval := congrArg Fin.val heq
        simp only [inY, Fin.val_natAdd] at hval
        have hsub := eY.symm.injective (Fin.ext (Nat.add_left_cancel hval))
        exact G.loopless (eIntY ⟨e.val - (extE.card + b), by omega⟩).val (congrArg Subtype.val hsub) }

/-! ### 3. Certified Even-Cycle Deletion & Degree-2 Chains (Section 1.3) -/

/-- Fault-tolerant walk certificate for deleting an edge set `F` with walk-length bound `R`. -/
structure SpecCycleCert {n m : ℕ} (G : Multigraph n m) (F : Finset (Fin m)) (R : ℕ) where
  mainWalk : Fin m → List (Fin m)
  backupWalk : Fin m → ℕ → List (Fin m)
  main_valid : ∀ e ∈ F,
    G.IsValidWalk F Finset.univ (G.u e) (G.v e) (mainWalk e) ∧ (mainWalk e).length ≤ R
  backup_valid : ∀ e ∈ F, ∀ (j : ℕ) (hj : j < (mainWalk e).length),
    G.IsValidWalk (insert ((mainWalk e).get ⟨j, hj⟩) F) Finset.univ (G.u e) (G.v e)
      (backupWalk e j) ∧ (backupWalk e j).length ≤ R

/-- Vertices touched by an edge list. -/
def specEdgeListVertices {n m : ℕ} (G : Multigraph n m) (ws : List (Fin m)) : Finset (Fin n) :=
  ws.foldr (fun e acc => insert (G.u e) (insert (G.v e) acc)) ∅

/-- Closed-neighborhood footprint of a cycle certificate. -/
def specCertFootprint {n m R : ℕ} (G : Multigraph n m) (C_vs : Finset (Fin n))
    (F : Finset (Fin m)) (cert : SpecCycleCert G F R) : Finset (Fin n) :=
  G.closedNbhd (C_vs ∪ F.biUnion fun e =>
    specEdgeListVertices G (cert.mainWalk e) ∪
    (Finset.range (cert.mainWalk e).length).biUnion fun j =>
      specEdgeListVertices G (cert.backupWalk e j))

/-- A maximal degree-2 chain between surviving cubic vertices `V_surv`. -/
structure SpecDegreeTwoChain {n m : ℕ} (G : Multigraph n m) (F_tot : Finset (Fin m))
    (V_surv : Finset (Fin n)) where
  startV : Fin n
  endV : Fin n
  edges : List (Fin m)
  internals : List (Fin n)
  start_surv : startV ∈ V_surv
  end_surv : endV ∈ V_surv
  nonempty : 0 < edges.length
  len_eq : edges.length = internals.length + 1
  internals_nodup : internals.Nodup
  internals_red : ∀ v ∈ internals, v ∉ V_surv
  edges_nodup : edges.Nodup
  edges_surv : ∀ e ∈ edges, e ∉ F_tot
  step_joins : ∀ (i : ℕ) (hi : i < edges.length),
    let a := if h0 : i = 0 then startV else internals.get ⟨i - 1, by omega⟩
    let b := if hlast : i + 1 = edges.length then endV else internals.get ⟨i, by omega⟩
    G.joins (edges.get ⟨i, hi⟩) a b

/-- Alternating edge subset selected along a degree-2 chain according to whether its
compressed edge is used (`true`) or unused (`false`). -/
def specLiftChainEdges {m : ℕ} (edges : List (Fin m)) (used : Bool) : Finset (Fin m) :=
  ((edges.zipIdx.filter (fun p => (p.2 % 2 == 0) == used)).map Prod.fst).toFinset

/-! ### 4. Continuous Pairwise-Independent Residue Derandomizer (Section 3) -/

/-- Continuous residue indicator `B_i(x, y) = 1[{y + (i+1) x} < q]` on `ℝ²`. -/
noncomputable def specResidueBitR (q : ℝ) (i : ℕ) (x y : ℝ) : ℝ :=
  if Int.fract (y + ((i + 1 : ℕ) : ℝ) * x) < q then 1 else 0

/-- Quadratic form `c₀ + ∑_i lin_i x_i + ∑_{i < j} quad_{ij} x_i x_j` on `ℝ^r`. -/
structure SpecQuadForm (r : ℕ) where
  c0 : ℝ
  lin : Fin r → ℝ
  quad : Fin r → Fin r → ℝ

/-- Evaluation of a quadratic form at `x : Fin r → ℝ`. -/
def SpecQuadForm.eval {r : ℕ} (Q : SpecQuadForm r) (x : Fin r → ℝ) : ℝ :=
  Q.c0 + (∑ i : Fin r, Q.lin i * x i) +
    ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j : Fin r => i.val < j.val),
      Q.quad i j * (x i * x j)

/-! ### 5. Prefix-Count Parallel Packing & Weighted Walk DP (Section 3) -/

/-- Descriptions matching prefix `pref` whose footprint avoids `B ∪ A`. -/
def specValidAvoid {u : ℕ} (desc : Finset (List Bool)) (fp : List Bool → Finset (Fin u))
    (B : Finset (Fin u)) (pref : List Bool) (A : Finset (Fin u)) : Finset (List Bool) :=
  desc.filter (fun s => pref <+: s ∧ Disjoint (fp s) (B ∪ A))

/-- Exclusion count `D(s; A)`. -/
def specCountAvoid {u : ℕ} (desc : Finset (List Bool)) (fp : List Bool → Finset (Fin u))
    (B : Finset (Fin u)) (pref : List Bool) (A : Finset (Fin u)) : ℕ :=
  (specValidAvoid desc fp B pref A).card

/-- Incidence count `D_i(s)`. -/
def specCountInc {u : ℕ} (desc : Finset (List Bool)) (fp : List Bool → Finset (Fin u))
    (B : Finset (Fin u)) (pref : List Bool) (i : Fin u) : ℕ :=
  ((specValidAvoid desc fp B pref ∅).filter (fun s => i ∈ fp s)).card

/-- Pair incidence count `D_{iv}(s)`. -/
def specCountIncPair {u : ℕ} (desc : Finset (List Bool)) (fp : List Bool → Finset (Fin u))
    (B : Finset (Fin u)) (pref : List Bool) (i v : Fin u) : ℕ :=
  ((specValidAvoid desc fp B pref ∅).filter (fun s => i ∈ fp s ∧ v ∈ fp s)).card

/-- Weighted walk DP recurrence `z_j(w)` over a multigraph `G`. -/
def specWeightedWalkDP {n m : ℕ} (G : Multigraph n m) (allowStep : ℕ → Fin m → Bool)
    (wgt : ℕ → Fin m → ℕ) (start : Fin n) : ℕ → Fin n → ℕ
  | 0, w => if w = start then 1 else 0
  | j + 1, w =>
      ∑ e : Fin m,
        if allowStep j e && decide (G.incVertex e w) then
          specWeightedWalkDP G allowStep wgt start j (G.otherEnd e w) * wgt j e
        else 0

/-- Exact enumeration of all step-allowed walks of length `len` from `start` to `w`. -/
def specAllowedWalksList {n m : ℕ} (G : Multigraph n m) (allowStep : ℕ → Fin m → Bool)
    (start : Fin n) : ℕ → Fin n → List (List (Fin m))
  | 0, w => if w = start then [[]] else []
  | j + 1, w =>
      (List.finRange m).flatMap fun e =>
        if allowStep j e && decide (G.incVertex e w) then
          (specAllowedWalksList G allowStep start j (G.otherEnd e w)).map (fun ws => ws ++ [e])
        else []

/-- Exact product weight of a walk defined by right-snoc. -/
def specWalkWeightSnoc {m : ℕ} (wgt : ℕ → Fin m → ℕ) : ℕ → List (Fin m) → ℕ
  | _, [] => 1
  | 0, _ :: _ => 1
  | j + 1, es =>
      match es.reverse with
      | [] => 1
      | e :: revInit => specWalkWeightSnoc wgt j revInit.reverse * wgt j e

/-! ### 6. Deterministic MIS Graph & Priority Predicates (Section 3) -/

/-- Simple graph on `Fin n` for deterministic parallel MIS. -/
structure SpecMISGraph (n : ℕ) where
  adj : Fin n → Finset (Fin n)
  loopless : ∀ v : Fin n, v ∉ adj v
  symm : ∀ u v : Fin n, u ∈ adj v ↔ v ∈ adj u

def SpecMISGraph.nbhd {n : ℕ} (G : SpecMISGraph n) (V : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  G.adj v ∩ V

def SpecMISGraph.curDeg {n : ℕ} (G : SpecMISGraph n) (V : Finset (Fin n)) (v : Fin n) : ℕ :=
  (G.nbhd V v).card

def SpecMISGraph.activeEdgeSum {n : ℕ} (G : SpecMISGraph n) (V : Finset (Fin n)) : ℕ :=
  ∑ v ∈ V, G.curDeg V v

def SpecMISGraph.prioLt {n : ℕ} (G : SpecMISGraph n) (V : Finset (Fin n)) (u v : Fin n) : Prop :=
  G.curDeg V u < G.curDeg V v ∨ (G.curDeg V u = G.curDeg V v ∧ u.val < v.val)

instance SpecMISGraph.instDecidablePrioLt {n : ℕ} (G : SpecMISGraph n) (V : Finset (Fin n)) (u v : Fin n) :
    Decidable (G.prioLt V u v) :=
  inferInstanceAs (Decidable (G.curDeg V u < G.curDeg V v ∨
    (G.curDeg V u = G.curDeg V v ∧ u.val < v.val)))

def SpecMISGraph.higher {n : ℕ} (G : SpecMISGraph n) (V : Finset (Fin n)) (u : Fin n) : Finset (Fin n) :=
  (G.nbhd V u).filter (fun w => G.prioLt V u w)

def SpecMISGraph.eligible {n : ℕ} (G : SpecMISGraph n) (V : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  (G.nbhd V v).filter (fun u => G.curDeg V u ≤ G.curDeg V v)

def SpecMISGraph.isGood {n : ℕ} (G : SpecMISGraph n) (V : Finset (Fin n)) (v : Fin n) : Prop :=
  G.curDeg V v ≤ 3 * (G.eligible V v).card

instance SpecMISGraph.instDecidableIsGood {n : ℕ} (G : SpecMISGraph n) (V : Finset (Fin n)) (v : Fin n) :
    Decidable (G.isGood V v) :=
  inferInstanceAs (Decidable (G.curDeg V v ≤ 3 * (G.eligible V v).card))

/-! ### 7. Laminar 3-Edge-Cut Uncrossing Helper (Section 3.1) -/

/-- Exact parity-driven uncrossing pair `(U, W)` for two crossing 3-edge-cut shores `S, T`. -/
def specUncrossPair {n : ℕ} (S T : Finset (Fin n)) : Finset (Fin n) × Finset (Fin n) :=
  if Odd (S ∩ T).card then (S ∩ T, S ∪ T) else (S \ T, T \ S)

/-! ### 8. Concrete Finite Witness Graphs (Introduction, Figure 1, Section 3) -/

/-- 10-vertex, 15-edge Petersen graph. -/
def specPetersenEdges : Fin 15 → Fin 10 × Fin 10
  | ⟨0, _⟩ => (0, 1)  | ⟨1, _⟩ => (1, 2)  | ⟨2, _⟩ => (2, 3)  | ⟨3, _⟩ => (3, 4)  | ⟨4, _⟩ => (4, 0)
  | ⟨5, _⟩ => (0, 5)  | ⟨6, _⟩ => (1, 6)  | ⟨7, _⟩ => (2, 7)  | ⟨8, _⟩ => (3, 8)  | ⟨9, _⟩ => (4, 9)
  | ⟨10, _⟩ => (5, 7) | ⟨11, _⟩ => (7, 9) | ⟨12, _⟩ => (9, 6) | ⟨13, _⟩ => (6, 8) | ⟨14, _⟩ => (8, 5)

def specPetersenGraph : Multigraph 10 15 where
  u e := (specPetersenEdges e).1
  v e := (specPetersenEdges e).2
  loopless := by decide

/-- 12-vertex, 18-edge `prism(6)` graph for Figure 1's two 4-port ladders (`w = 2` vs `w = 4`). -/
def specPrism6Edges (e : Fin 18) : Fin 12 × Fin 12 :=
  match e.val with
  | 0 => (0, 1)  | 1 => (1, 2)  | 2 => (2, 3)  | 3 => (3, 4)  | 4 => (4, 5)  | 5 => (5, 0)
  | 6 => (6, 7)  | 7 => (7, 8)  | 8 => (8, 9)  | 9 => (9, 10) | 10 => (10, 11) | 11 => (11, 6)
  | 12 => (0, 6) | 13 => (1, 7) | 14 => (2, 8) | 15 => (3, 9) | 16 => (4, 10) | _ => (5, 11)

def specPrism6Graph : Multigraph 12 18 where
  u e := (specPrism6Edges e).1
  v e := (specPrism6Edges e).2
  loopless := by decide

/-- 4-vertex, 6-edge `K_4` multigraph for exact joint certificate DP witness. -/
def specK4Edges (e : Fin 6) : Fin 4 × Fin 4 :=
  match e.val with
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3)
  | 3 => (1, 2) | 4 => (1, 3) | _ => (2, 3)

def specK4Graph : Multigraph 4 6 where
  u e := (specK4Edges e).1
  v e := (specK4Edges e).2
  loopless := by decide

/-- Total valid joint certificate blocks on `K_4` with `F = {0, 5}` and walk-length bound `R`. -/
def specK4JointCertCount (R : ℕ) : ℕ :=
  let F : Finset (Fin 6) := {0, 5}
  let slotCount (f : Fin 6) : ℕ :=
    (List.range (R + 1)).foldl (fun acc len =>
      acc + specWeightedWalkDP specK4Graph (fun _ e => decide (e ∉ F ∧ e ≠ f)) (fun _ _ => 1) 0 len 1) 0
  (List.range (R + 1)).foldl (fun acc s =>
    acc + specWeightedWalkDP specK4Graph (fun _ e => decide (e ∉ F)) (fun _ f => slotCount f) 0 s 1) 0

/-- 10-vertex, 15-edge cubic multigraph with crossing 3-edge cuts and explicit WSPM. -/
def specCrossingMultigraphEdges (e : Fin 15) : Fin 10 × Fin 10 :=
  match e.val with
  | 0 => (1, 2) | 1 => (1, 3) | 2 => (2, 3)
  | 3 => (0, 4) | 4 => (1, 5) | 5 => (4, 5) | 6 => (4, 5)
  | 7 => (0, 6) | 8 => (2, 7) | 9 => (6, 7) | 10 => (6, 7)
  | 11 => (0, 8) | 12 => (3, 9) | 13 => (8, 9) | _ => (8, 9)

def specCrossingMultigraph : Multigraph 10 15 where
  u e := (specCrossingMultigraphEdges e).1
  v e := (specCrossingMultigraphEdges e).2
  loopless := by decide

end PetersenNC.SpecDefs
