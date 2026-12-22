module

public import PetersenNC.Defs
public import PetersenNC.SpecDefs

@[expose] public section

/-!
# PetersenNC.SpecGate

Pure specification gate for *Deterministic NC Perfect Matching and Well-Spread
Perfect Matchings in Bridgeless Cubic Multigraphs* (`deterministic-nc-petersen-bridgeless-cubic`).

**Pure-Specification Import Firewall**: This file imports ONLY `PetersenNC.Defs` and
`PetersenNC.SpecDefs` (which import only Mathlib) — ZERO proof modules.
Every headline theorem, lemma, structural proposition, arithmetic envelope, and finite
witness of the manuscript is stated here as a closed `Prop` definition (`*Stmt`), proved
in `PetersenNC.MainTheorem`, and read back character-for-character via native `rfl`.
-/

namespace PetersenNC.SpecGate

open scoped BigOperators
open PetersenNC PetersenNC.SpecDefs Multigraph

/-! ### Part 1: Foundations — Cubic Handshaking, Cuts & Petersen Class (`Basic`) -/

def cubicCutParityStmt : Prop :=
  ∀ {n m : ℕ} (G : Multigraph n m), G.IsCubic →
    (3 * n = 2 * m ∧ Even n) ∧
    ∀ S : Finset (Fin n), 3 * S.card = 2 * (G.internalEdges S).card + (G.bd S).card ∧
      (G.bd S).card % 2 = S.card % 2

def cutSubmodularPosimodularStmt : Prop :=
  ∀ {n m : ℕ} (G : Multigraph n m) (X Y : Finset (Fin n)),
    (G.bd (X ∩ Y)).card + (G.bd (X ∪ Y)).card ≤ (G.bd X).card + (G.bd Y).card ∧
    (G.bd (X \ Y)).card + (G.bd (Y \ X)).card ≤ (G.bd X).card + (G.bd Y).card

def petersenClassCutGeTwoStmt : Prop :=
  ∀ {n m : ℕ} (G : Multigraph n m),
    (G.IsPetersenClass ↔
      G.IsCubic ∧ ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → 2 ≤ (G.bd S).card) ∧
    (G.IsPetersenClass → ∀ S : Finset (Fin n), Odd S.card → 3 ≤ (G.bd S).card)

def isPetersenClassCompSoundStmt : Prop :=
  ∀ {n m : ℕ} (G : Multigraph n m),
    G.isPetersenClassComp = true ↔ G.IsPetersenClass

def perfectMatchingTwoThreeCutStmt : Prop :=
  ∀ {n m : ℕ} (G : Multigraph n m), G.IsCubic →
    ∀ M : Finset (Fin m), G.IsPerfectMatching M →
      (∀ S : Finset (Fin n), (G.bd S).card = 2 → (M ∩ G.bd S).card = 0 ∨ (M ∩ G.bd S).card = 2) ∧
      (∀ S : Finset (Fin n), (G.bd S).card = 3 → (M ∩ G.bd S).card = 1 ∨ (M ∩ G.bd S).card = 3)

/-! ### Part 2: Tutte–Berge, Petersen's Theorem & Small Solver (`SmallSolver`) -/

def tutteBergeMultigraphStmt : Prop :=
  ∀ {n m : ℕ} (G : Multigraph n m) (M : Finset (Fin m)), G.IsMatching M →
    ∀ S : Finset (Fin n), G.oddCompCount S + 2 * M.card ≤ n + S.card

def tutteSufficiencyMultigraphStmt : Prop :=
  ∀ {n m : ℕ} (G : Multigraph n m),
    (∀ S : Finset (Fin n), G.oddCompCount S ≤ S.card) →
    ∃ M : Finset (Fin m), G.IsPerfectMatching M

def petersenPrescribedEdgeStmt : Prop :=
  ∀ {n m : ℕ} (G : Multigraph n m), G.IsPetersenClass →
    ∀ e₀ : Fin m, ∃ M : Finset (Fin m), G.IsPerfectMatching M ∧ e₀ ∈ M

def petersenForbiddenEdgeStmt : Prop :=
  ∀ {n m : ℕ} (G : Multigraph n m), G.IsPetersenClass →
    ∀ e₀ : Fin m, ∃ M : Finset (Fin m), G.IsPerfectMatching M ∧ e₀ ∉ M

def threePortTutteAndLiftStmt : Prop :=
  ∀ {n m : ℕ} (G : Multigraph n m), G.IsPetersenClass →
    ∀ (X : Finset (Fin n)), (G.bd X).card = 3 →
      ∀ (p : Fin m), p ∈ G.bd X → ∀ (u : Fin n), u ∈ X → G.incVertex p u →
        (∀ S : Finset (Fin n), S ⊆ X.erase u →
          3 * ((G.components ∅ ((X.erase u) \ S)).filter (fun C => Odd C.card)).card ≤
            3 * S.card + 4) ∧
        ∃ M : Finset (Fin m), G.IsPerfectMatchingOn (X.erase u) M

def twoPortBothPatternsExistStmt : Prop :=
  ∀ {n m : ℕ} (G : Multigraph n m), G.IsPetersenClass →
    ∀ (X : Finset (Fin n)), X.Nonempty → X ≠ Finset.univ → (G.bd X).card = 2 →
      (∃ M₀ : Finset (Fin m), G.IsPerfectMatchingOn X M₀) ∧
      (∃ p₁ p₂ : Fin m, p₁ ≠ p₂ ∧ G.bd X = {p₁, p₂} ∧
        ∃ u₁ u₂ : Fin n, u₁ ∈ X ∧ u₂ ∈ X ∧ u₁ ≠ u₂ ∧
          G.incVertex p₁ u₁ ∧ G.incVertex p₂ u₂ ∧
          ∃ M₂ : Finset (Fin m), G.IsPerfectMatchingOn (X \ {u₁, u₂}) M₂)

/-! ### Part 3: Shore Signatures, Substitution & Figure 1 Witness (`ShoreSignature`) -/

def signatureCardEqStmt : Prop :=
  (∀ b : ℕ, Fintype.card (SpecShoreSignature b) = 2 ^ (2 ^ b) * b ^ b * 2 ^ (b ^ b)) ∧
  (∀ b0 : ℕ, ∑ b ∈ Finset.Icc 1 b0, Fintype.card (SpecShoreSignature b) = Q_bound b0)

def noPortlessComponentStmt : Prop :=
  ∀ {n m b : ℕ} (G : Multigraph n m), G.IsConnected → G.IsBridgeless →
    ∀ (X : Finset (Fin n)), X ≠ Finset.univ →
      ∀ (pn : SpecPortNumbering G X b) (drop : Finset (Fin m)), drop.card ≤ 1 →
        ∀ x ∈ X, ∃ i : Fin b, G.Reachable drop X x (pn.insideEnd i)

def componentHitsTwoPortsStmt : Prop :=
  ∀ {n m b : ℕ} (G : Multigraph n m), G.IsConnected → G.IsBridgeless →
    ∀ (X : Finset (Fin n)), X ≠ Finset.univ →
      ∀ (pn : SpecPortNumbering G X b),
        ∀ x ∈ X, ∃ i j : Fin b, i ≠ j ∧
          G.Reachable ∅ X x (pn.insideEnd i) ∧ G.Reachable ∅ X x (pn.insideEnd j)

def shoreSubstitutionPetersenAndLiftStmt : Prop :=
  ∀ {n m b : ℕ} (G : Multigraph n m), G.IsPetersenClass →
    ∀ (X : Finset (Fin n)), X.Nonempty → X ≠ Finset.univ → ∀ (pnX : SpecPortNumbering G X b),
    ∀ (Y : Finset (Fin n)), Y.Nonempty → Y ≠ Finset.univ → ∀ (pnY : SpecPortNumbering G Y b),
      specShoreSignature G X pnX = specShoreSignature G Y pnY →
      let G' := specSubstituteShore G X pnX Y pnY
      G'.IsPetersenClass ∧
      (Y.card < X.card → (Finset.univ \ X).card + Y.card < n) ∧
      (∀ M', G'.IsPerfectMatching M' →
        ∃ M, G.IsPerfectMatching M ∧
          (∀ (e : {e : Fin m // e ∈ G.internalEdges (Finset.univ \ X)}),
            e.val ∈ M ↔ specSubstExtEdge G X Y b e ∈ M') ∧
          (∀ i : Fin b, pnX.ports i ∈ M ↔ specSubstPortEdge G X Y i ∈ M'))

def figure1LadderSameSignatureStmt : Prop :=
  let Y : Finset (Fin 12) := {0, 1, 6, 7}
  let X : Finset (Fin 12) := {0, 1, 2, 3, 6, 7, 8, 9}
  specPrism6Graph.IsPetersenClass ∧
  Y.card = 4 ∧ X.card = 8 ∧
  ∃ (pnY : SpecPortNumbering specPrism6Graph Y 4) (pnX : SpecPortNumbering specPrism6Graph X 4),
    specShoreSignature specPrism6Graph Y pnY = specShoreSignature specPrism6Graph X pnX

/-! ### Part 4: Certified Even-Cycle Deletion, Suppression & Petersen Counterexample (`CertifiedCycle`) -/

def disjointFootprintsAvoidDeletedStmt : Prop :=
  ∀ {n m R : ℕ} (G : Multigraph n m) (C₁ C₂ : Finset (Fin n)) (F₁ F₂ : Finset (Fin m))
    (cert₁ : SpecCycleCert G F₁ R) (cert₂ : SpecCycleCert G F₂ R),
    (∀ e ∈ F₂, G.u e ∈ C₂ ∧ G.v e ∈ C₂) →
    Disjoint (specCertFootprint G C₁ F₁ cert₁) (specCertFootprint G C₂ F₂ cert₂) →
    ∀ e ∈ F₁,
      (∀ f ∈ cert₁.mainWalk e, f ∉ F₂) ∧
      (∀ (j : ℕ), j < (cert₁.mainWalk e).length → ∀ f ∈ cert₁.backupWalk e j, f ∉ F₂)

def singleCertDeletionBridgelessStmt : Prop :=
  ∀ {n m R : ℕ} (G : Multigraph n m), G.IsConnected → G.IsBridgeless →
    ∀ (F : Finset (Fin m)), SpecCycleCert G F R →
      G.IsConnectedDrop F ∧ G.IsBridgelessDrop F

def simultaneousCertDeletionBridgelessStmt : Prop :=
  ∀ {n m r R : ℕ} (G : Multigraph n m), G.IsConnected → G.IsBridgeless →
    ∀ (C_vs : Fin r → Finset (Fin n)) (F : Fin r → Finset (Fin m))
      (certs : ∀ i : Fin r, SpecCycleCert G (F i) R),
      (∀ i : Fin r, ∀ e ∈ F i, G.u e ∈ C_vs i ∧ G.v e ∈ C_vs i) →
      (∀ i j : Fin r, i ≠ j →
        Disjoint (specCertFootprint G (C_vs i) (F i) (certs i))
                 (specCertFootprint G (C_vs j) (F j) (certs j))) →
      G.IsConnectedDrop (Finset.univ.biUnion F) ∧ G.IsBridgelessDrop (Finset.univ.biUnion F)

def chainAlternatesAndOddLengthStmt : Prop :=
  ∀ {n m : ℕ} (G : Multigraph n m) (F_tot R_tot : Finset (Fin m)) (V_surv : Finset (Fin n)),
    Disjoint R_tot F_tot →
    G.IsPerfectMatchingOn (Finset.univ \ V_surv) R_tot →
    (∀ v, v ∉ V_surv → ((Finset.univ \ F_tot).filter (fun e => G.incVertex e v)).card = 2) →
    ∀ ch : SpecDegreeTwoChain G F_tot V_surv,
      (∀ (i : ℕ) (hi : i < ch.edges.length), (ch.edges.get ⟨i, hi⟩ ∈ R_tot) ↔ Odd i) ∧
      Odd ch.edges.length ∧ Even ch.internals.length

def chainNoLoopAndLiftCoverageStmt : Prop :=
  ∀ {n m : ℕ} (G : Multigraph n m) (F_tot : Finset (Fin m)) (V_surv : Finset (Fin n)),
    G.IsConnectedDrop F_tot → G.IsBridgelessDrop F_tot →
    (∀ v ∈ V_surv, ((Finset.univ \ F_tot).filter (fun e => G.incVertex e v)).card = 3) →
    (∀ v, v ∉ V_surv → ((Finset.univ \ F_tot).filter (fun e => G.incVertex e v)).card = 2) →
    ∀ ch : SpecDegreeTwoChain G F_tot V_surv,
      ch.startV ≠ ch.endV ∧
      (Odd ch.edges.length → ∀ used : Bool,
        (∀ e ∈ specLiftChainEdges ch.edges used, e ∈ ch.edges) ∧
        (∀ v ∈ ch.internals,
          ((specLiftChainEdges ch.edges used).filter (fun e => G.incVertex e v)).card = 1) ∧
        ((specLiftChainEdges ch.edges used).filter (fun e => G.incVertex e ch.startV)).card =
          (if used then 1 else 0) ∧
        ((specLiftChainEdges ch.edges used).filter (fun e => G.incVertex e ch.endV)).card =
          (if used then 1 else 0))

def suppressionMatchingLiftStmt : Prop :=
  ∀ {n m n' m' : ℕ} (G : Multigraph n m) (H : Multigraph n' m')
    (F_tot : Finset (Fin m)) (V_surv V_cyc : Finset (Fin n)) (R_cyc : Finset (Fin m))
    (vMap : Fin n' ≃ {v : Fin n // v ∈ V_surv})
    (chains : Fin m' → SpecDegreeTwoChain G F_tot V_surv),
    (∀ j : Fin m', (chains j).startV = (vMap (H.u j)).val ∧ (chains j).endV = (vMap (H.v j)).val) →
    (∀ j : Fin m', Odd (chains j).edges.length) →
    (∀ j₁ j₂ : Fin m', j₁ ≠ j₂ → Disjoint (chains j₁).edges.toFinset (chains j₂).edges.toFinset) →
    (∀ j₁ j₂ : Fin m', j₁ ≠ j₂ → Disjoint (chains j₁).internals.toFinset (chains j₂).internals.toFinset) →
    Disjoint V_cyc V_surv →
    (∀ j : Fin m', Disjoint V_cyc (chains j).internals.toFinset) →
    (∀ v : Fin n, v ∉ V_surv → v ∈ V_cyc ∨ ∃ j : Fin m', v ∈ (chains j).internals) →
    G.IsPerfectMatchingOn V_cyc R_cyc →
    Disjoint R_cyc F_tot →
    (∀ j : Fin m', Disjoint R_cyc (chains j).edges.toFinset) →
    ∀ M_H : Finset (Fin m'), H.IsPerfectMatching M_H →
      let M_G := R_cyc ∪ Finset.univ.biUnion fun j : Fin m' =>
        specLiftChainEdges (chains j).edges (decide (j ∈ M_H))
      G.IsPerfectMatching M_G ∧ Disjoint M_G F_tot ∧
      ∀ (j_prot : Fin m') (e_prot : Fin m), (chains j_prot).edges = [e_prot] →
        (e_prot ∈ M_G ↔ j_prot ∈ M_H)

def petersenEightCycleBothHalvesBridgeStmt : Prop :=
  let vs : List (Fin 10) := [2, 3, 4, 9, 6, 8, 5, 7]
  let es : List (Fin 15) := [2, 3, 9, 12, 13, 14, 10, 7]
  let F0 : Finset (Fin 15) := {2, 9, 13, 10}
  let F1 : Finset (Fin 15) := {3, 12, 14, 7}
  let W0 : Finset (Fin 10) := {0, 3, 4, 5, 8}
  let W1 : Finset (Fin 10) := {0, 4, 5, 7, 9}
  specPetersenGraph.IsPetersenClass ∧
  specPetersenGraph.IsSimpleEvenCycle vs es ∧
  specPetersenGraph.bd W0 \ F0 = {0} ∧
  specPetersenGraph.bd W1 \ F1 = {0} ∧
  specPetersenGraph.IsBridgeDrop F0 0 ∧
  specPetersenGraph.IsBridgeDrop F1 0

/-! ### Part 5: Section 2.1–2.2 Expander Decomposition, Girth Density, Diameter & Lemma 2 (`ProgressWitness`) -/

def expanderDecompositionExistsStmt : Prop :=
  ∀ {n m : ℕ} (G : Multigraph n m) (k : ℕ), 1 ≤ k →
    ∀ (s t : ℕ) (W : Finset (Fin n)), W.card ≤ s → W.card ≤ 2 ^ t →
      ∃ P : Finset (Finset (Fin n)),
        (∀ H ∈ P, H.Nonempty) ∧
        (P : Set (Finset (Fin n))).PairwiseDisjoint id ∧
        P.biUnion id = W ∧
        (∀ H ∈ P, SpecIsExpanderPiece G k H) ∧
        k * (G.internalEdges W \ P.biUnion G.internalEdges).card ≤ W.card * t

def marksCountBoundStmt : Prop :=
  ∀ {n m : ℕ} (G : Multigraph n m), G.IsCubic →
    ∀ (Z : Finset (Fin n)) (P : Finset (Finset (Fin n))),
      (P : Set (Finset (Fin n))).PairwiseDisjoint id →
      P.biUnion id = Finset.univ \ Z →
      ((Finset.univ \ Z).filter
        (fun v => ∃ H ∈ P, v ∈ H ∧ (G.incEdges v ∩ G.internalEdges H).card < 3)).card ≤
      3 * Z.card + 2 * (G.internalEdges (Finset.univ \ Z) \ P.biUnion G.internalEdges).card

def noShortEvenCycleDensityStmt : Prop :=
  ∀ {n m : ℕ} (G : Multigraph n m) (h : ℕ), 1 ≤ h →
    ∀ (V : Finset (Fin n)), V.card ≤ 2 ^ h →
      (∀ v ∈ V, (G.incEdges v ∩ G.internalEdges V).card ≤ 3) →
      SpecIsSimpleTriangleFreeOn G V →
      SpecHasNoShortEvenCycleOn G V (256 * h) →
      4 * (G.internalEdges V).card ≤ 5 * V.card

def countingReductionStmt : Prop :=
  ∀ {n m : ℕ} (G : Multigraph n m), G.IsCubic →
    ∀ (U : Finset (Fin n)), 4 * (G.internalEdges U).card ≤ 5 * U.card →
      ∀ (zCard dCard L a : ℕ), n - U.card ≤ zCard + dCard + L * a →
        n ≤ 7 * (zCard + dCard + L * a)

def absorptionProgressStmt : Prop :=
  ∀ (n zCard bCard dCard L a Q h k : ℕ), 1 ≤ k →
    n ≤ 7 * (zCard + dCard + L * a) →
    k * dCard ≤ 3 * k * zCard + 2 * n * h →
    a ≤ 2 * (Q + 2) * dCard →
    let A := 1 + 2 * L * (Q + 2)
    k * n ≤ 7 * (1 + 3 * A) * k * zCard + 14 * A * n * h ∧
    (28 * A * h ≤ k → n ≤ 14 * (1 + 3 * A) * zCard) ∧
    (28 * A * h ≤ k → zCard ≤ 4 * bCard → n ≤ 56 * (1 + 3 * A) * bCard)

def expanderFaultTolerantDiameterStmt : Prop :=
  ∀ {n m : ℕ} (G : Multigraph n m) (H : Finset (Fin n)),
    (∀ v ∈ H, (G.incEdges v ∩ G.internalEdges H).card ≤ 3) →
    ∀ (k h : ℕ), 1 ≤ k → 1 ≤ h →
      SpecIsExpanderPiece G k H → H.card ≤ 2 ^ h →
      ∀ (drop : Finset (Fin m)) (q : ℕ), drop.card ≤ q →
        ∀ x ∈ H, ∀ y ∈ H, G.Reachable drop H x y →
          ∃ ws : List (Fin m), G.IsValidWalk drop H x y ws ∧
            ws.length ≤ 2 * (2 * k * q + 12 * k * h + 2)

def witnessOrCycleCertificateStmt : Prop :=
  ∀ {n m : ℕ} (G : Multigraph n m) (H : Finset (Fin n)),
    (∀ v ∈ H, (G.incEdges v ∩ G.internalEdges H).card ≤ 3) →
    ∀ (k h L : ℕ), 1 ≤ k → 1 ≤ h →
      SpecIsExpanderPiece G k H → H.card ≤ 2 ^ h →
      ∀ (F : Finset (Fin m)), F ⊆ G.internalEdges H → F.card ≤ L →
        (∃ X ⊆ H, (specInducedCut G H X ∩ F).Nonempty ∧ (specInducedCut G H X \ F).card ≤ 1) ∨
        (∀ e ∈ F,
          (∃ ws : List (Fin m), G.IsValidWalk F H (G.u e) (G.v e) ws ∧
            ws.length ≤ 2 * (2 * k * (L + 1) + 12 * k * h + 2)) ∧
          (∀ f ∈ G.internalEdges H,
            ∃ ws : List (Fin m), G.IsValidWalk (insert f F) H (G.u e) (G.v e) ws ∧
              ws.length ≤ 2 * (2 * k * (L + 1) + 12 * k * h + 2)))

def lemNestDifferentCyclesStmt : Prop :=
  ∀ {n m L_bound k K : ℕ} (G : Multigraph n m) (H : Finset (Fin n)) (root : Fin n),
    SpecIsExpanderPiece G k H →
    (∀ F : Finset (Fin m), F.card ≤ L_bound / 2 → k * (F.card + 1) ≤ K) →
    ∀ (Vi Vj : Finset (Fin n)) (Fi Fj : Finset (Fin m)),
      Vi ⊆ H → Vj ⊆ H →
      Fi ⊆ G.internalEdges Vi → Fj ⊆ G.internalEdges Vj →
      Fi.card ≤ L_bound / 2 → Fj.card ≤ L_bound / 2 →
      Disjoint Vi Vj →
      ∀ (X Y : Finset (Fin n)),
        SpecIsChosenWitness G H K root Fi X →
        SpecIsChosenWitness G H K root Fj Y →
        (Vj ⊆ X ∨ Disjoint Vj X) →
        (Vi ⊆ Y ∨ Disjoint Vi Y) →
        (Vj ⊆ X → Y ⊂ X) ∧ (¬ Vj ⊆ X → ¬ Vi ⊆ Y → Disjoint X Y)

/-! ### Part 6: Section 2.3 Shortest-Cycle Attachments & Lemma 3 (`ShortestCycleAttach`) -/

def attachmentDensityBoundStmt : Prop :=
  ∀ {n m : ℕ} (G : Multigraph n m), G.IsCubic →
    ∀ (U V_C : Finset (Fin n)), Disjoint U V_C →
      4 * (G.internalEdges U).card ≤ 5 * U.card →
      3 * U.card = 2 * (G.internalEdges U).card + (G.edgesBetween U V_C).card +
        (G.bd U \ G.edgesBetween U V_C).card ∧
      U.card ≤ 2 * ((G.edgesBetween U V_C).card + (G.bd U \ G.edgesBetween U V_C).card)

def attachmentEndsDistinctStmt : Prop :=
  ∀ {n m : ℕ} (G : Multigraph n m), G.IsCubic →
    ∀ (vs : List (Fin n)) (es : List (Fin m)), G.IsSimpleCycle vs es →
      ∀ (U : Finset (Fin n)), Disjoint U vs.toFinset →
        (∀ e₁ ∈ G.edgesBetween U vs.toFinset, ∀ e₂ ∈ G.edgesBetween U vs.toFinset,
          ∀ c ∈ vs.toFinset, G.incVertex e₁ c → G.incVertex e₂ c → e₁ = e₂) ∧
        (G.edgesBetween U vs.toFinset).card ≤ es.length

def threeCloseAttachmentsImpossibleStmt : Prop :=
  ∀ {n m : ℕ} (G : Multigraph n m) (W U : Finset (Fin n))
    (vs : List (Fin n)) (es : List (Fin m)),
    G.IsSimpleEvenCycle vs es →
    (∀ v ∈ vs, v ∈ W) → U ⊆ W → Disjoint U vs.toFinset →
    SpecHasNoShortEvenCycleOn G W (es.length - 1) →
    ∀ r : ℕ, 2 * r + 4 < es.length →
      ∀ (a : Fin 3 → Fin n) (e : Fin 3 → Fin m) (pos : Fin 3 → Fin vs.length) (depth : Fin 3 → ℕ),
        Function.Injective pos → Function.Injective e →
        (∀ k : Fin 3, G.joins (e k) (vs.get (pos k)) (a k)) →
        (∀ p q : Fin 3, p ≠ q →
          ∃ (pv : List (Fin n)) (pe : List (Fin m)) (_hlen : pv.length = pe.length + 1),
            pv.Nodup ∧ pe.Nodup ∧ (∀ v ∈ pv, v ∈ U) ∧
            pv.get ⟨0, by omega⟩ = a p ∧ pv.get ⟨pe.length, by omega⟩ = a q ∧
            (∀ i (hi : i < pe.length), G.joins (pe.get ⟨i, hi⟩) (pv.get ⟨i, by omega⟩) (pv.get ⟨i + 1, by omega⟩)) ∧
            pe.length ≤ r ∧ Even (pe.length + depth p + depth q)) →
        False

def cyclicGapAveragingAndEqGapsStmt : Prop :=
  (∀ (t S : ℕ) (ht : 3 ≤ t) (g : Fin t → ℕ), (∑ k : Fin t, g k) ≤ S →
    ∃ k : Fin t, g k + g ⟨(k.val + 1) % t, Nat.mod_lt _ (by omega)⟩ ≤ 2 * S / t) ∧
  (∀ (p t b : ℕ), b ≤ 2 → 3 ≤ t → p ≤ 2 * (t + b) → 4 * (p - 1) / t ≤ 12)

def largeCycleAtMostTwoAttachmentsStmt : Prop :=
  ∀ {n m : ℕ} (G : Multigraph n m), G.IsCubic →
    ∀ (W U : Finset (Fin n)) (vs : List (Fin n)) (es : List (Fin m)),
      G.IsSimpleEvenCycle vs es → 32 ≤ es.length →
      (∀ v ∈ vs, v ∈ W) → U ⊆ W → Disjoint U vs.toFinset →
      SpecHasNoShortEvenCycleOn G W (es.length - 1) →
      U.Nonempty → (∀ a ∈ U, ∀ c ∈ U, G.Reachable ∅ U a c) →
      4 * (G.internalEdges U).card ≤ 5 * U.card →
      (G.bd U \ G.edgesBetween U vs.toFinset).card ≤ 2 →
      (G.edgesBetween U vs.toFinset).card ≤ 2

def shortExtPathAndAtMostOneStmt : Prop :=
  (∀ {n m : ℕ} (G : Multigraph n m) (W : Finset (Fin n)) (vs : List (Fin n)) (es : List (Fin m)),
    G.IsSimpleEvenCycle vs es → 8 ≤ es.length →
    (∀ v ∈ vs, v ∈ W) → SpecIsSimpleTriangleFreeOn G W →
    SpecHasNoShortEvenCycleOn G W (es.length - 1) →
    ∀ P : SpecShortExtPath G W vs es,
      Odd (P.edges.length + P.ia.val + P.ib.val) ∧
      P.edges.length < (P.ib.val + es.length - P.ia.val) % es.length ∧
      P.edges.length < (P.ia.val + es.length - P.ib.val) % es.length) ∧
  (∀ {n m : ℕ} (G : Multigraph n m), G.IsCubic →
    ∀ (W : Finset (Fin n)) (vs : List (Fin n)) (es : List (Fin m)),
      G.IsSimpleEvenCycle vs es → 10 ≤ es.length →
      (∀ v ∈ vs, v ∈ W) → SpecIsSimpleTriangleFreeOn G W →
      SpecHasNoShortEvenCycleOn G W (es.length - 1) →
      ∀ P₁ P₂ : SpecShortExtPath G W vs es, P₁.edges.toFinset ≠ P₂.edges.toFinset → False)

def lemOneExteriorEdgeStmt : Prop :=
  ∀ {n m : ℕ} (G : Multigraph n m), G.IsCubic →
    ∀ (W U : Finset (Fin n)) (vs : List (Fin n)) (es : List (Fin m)),
      G.IsSimpleEvenCycle vs es → 10 ≤ es.length →
      (∀ v ∈ vs, v ∈ W) → U ⊆ W → Disjoint U vs.toFinset →
      SpecIsSimpleTriangleFreeOn G W →
      SpecHasNoShortEvenCycleOn G W (es.length - 1) →
      U.Nonempty → (∀ a ∈ U, ∀ c ∈ U, G.Reachable ∅ U a c) →
      4 * (G.internalEdges U).card ≤ 5 * U.card →
      SpecHasNoShortEvenCycleOn G U 64 →
      (G.bd U \ G.edgesBetween U vs.toFinset).card ≤ 1 →
      ((G.bd U).card ≤ 3 → U.card = 1) →
      U.card = 1 ∧ (G.edgesBetween U vs.toFinset).card = 2 ∧
      (G.bd U \ G.edgesBetween U vs.toFinset).card = 1

/-! ### Part 7: Sections 2.4–2.5 Mark Forcing, Interfaces, Full Lemma 1 & NC Envelopes (`MarkForcing`) -/

def simpleCycleCutEvenStmt : Prop :=
  ∀ {n m : ℕ} (G : Multigraph n m) (vs : List (Fin n)) (es : List (Fin m)),
    G.IsSimpleCycle vs es → ∀ X : Finset (Fin n), Even (es.toFinset ∩ G.bd X).card

def cleanWitnessTGeFStmt : Prop :=
  ∀ {n m : ℕ} (G : Multigraph n m), G.IsCubic →
    ∀ (vs : List (Fin n)) (es : List (Fin m)), G.IsSimpleEvenCycle vs es →
      ∀ (parity : Bool) (X : Finset (Fin n)),
        (G.bd X \ Multigraph.altHalf es parity).card ≤ 1 →
        ((G.bd X).card ≤ 3 → X.card = 1) →
        4 ≤ (G.bd X).card ∧
        3 ≤ (G.bd X ∩ Multigraph.altHalf es parity).card ∧
        (G.bd X ∩ Multigraph.altHalf es parity).card ≤ (X ∩ vs.toFinset).card ∧
        (G.bd X ∩ Multigraph.altHalf es parity).card ≤ es.length / 2

def markForcingLen4And6Stmt : Prop :=
  (∀ {n m : ℕ} (G : Multigraph n m), G.IsCubic →
    ∀ (vs : List (Fin n)) (es : List (Fin m)), G.IsSimpleEvenCycle vs es → es.length = 4 →
      ∀ (parity : Bool) (X : Finset (Fin n)),
        (G.bd X \ Multigraph.altHalf es parity).card ≤ 1 →
        ((G.bd X).card ≤ 3 → X.card = 1) → False) ∧
  (∀ {n m : ℕ} (G : Multigraph n m), G.IsCubic →
    ∀ (W X : Finset (Fin n)) (vs : List (Fin n)) (es : List (Fin m)),
      G.IsSimpleEvenCycle vs es → es.length = 6 → ∀ parity : Bool,
        (∀ v ∈ vs, v ∈ W) → X ⊆ W → X.Nonempty → SpecIsSimpleTriangleFreeOn G W →
        SpecHasNoShortEvenCycleOn G W 5 →
        (G.bd X \ Multigraph.altHalf es parity).card ≤ 1 →
        (∀ S ⊆ X, S.Nonempty → 3 ≤ (G.bd S).card) →
        (∀ S ⊆ X, S.Nonempty → (G.bd S).card ≤ 3 → S.card = 1) → False)

def markForcingLen8Stmt : Prop :=
  ∀ {n m : ℕ} (G : Multigraph n m), G.IsCubic →
    ∀ (W X : Finset (Fin n)) (vs : List (Fin n)) (es : List (Fin m)),
      G.IsSimpleEvenCycle vs es → es.length = 8 → ∀ parity : Bool,
        (∀ v ∈ vs, v ∈ W) → X ⊆ W → X.Nonempty → SpecIsSimpleTriangleFreeOn G W →
        SpecHasNoShortEvenCycleOn G W 7 →
        (G.bd X \ Multigraph.altHalf es parity).card ≤ 1 →
        (∀ S ⊆ X, S.Nonempty → 3 ≤ (G.bd S).card) →
        (∀ S ⊆ X, S.Nonempty → (G.bd S).card ≤ 3 → S.card = 1) →
        (∀ U ∈ G.components ∅ (X \ vs.toFinset), 4 * (G.internalEdges U).card ≤ 5 * U.card) →
        (∀ U ∈ G.components ∅ (X \ vs.toFinset), SpecHasNoShortEvenCycleOn G U 10) → False

def markForcingLenGe10Stmt : Prop :=
  ∀ {n m : ℕ} (G : Multigraph n m), G.IsCubic →
    ∀ (W X : Finset (Fin n)) (vs : List (Fin n)) (es : List (Fin m)),
      G.IsSimpleEvenCycle vs es → 10 ≤ es.length → ∀ parity : Bool,
        (∀ v ∈ vs, v ∈ W) → X ⊆ W → X.Nonempty → SpecIsSimpleTriangleFreeOn G W →
        SpecHasNoShortEvenCycleOn G W (es.length - 1) →
        (G.bd X \ Multigraph.altHalf es parity).card ≤ 1 →
        (∀ S ⊆ X, S.Nonempty → (G.bd S).card ≤ 3 → S.card = 1) →
        (∀ U ∈ G.components ∅ (X \ vs.toFinset), 4 * (G.internalEdges U).card ≤ 5 * U.card) →
        (∀ U ∈ G.components ∅ (X \ vs.toFinset), SpecHasNoShortEvenCycleOn G U 64) → False

def everyMinimalCleanWitnessHasMarkStmt : Prop :=
  ∀ {n m : ℕ} (G : Multigraph n m), G.IsCubic →
    ∀ (W X D : Finset (Fin n)) (vs : List (Fin n)) (es : List (Fin m)),
      G.IsSimpleEvenCycle vs es → ∀ parity : Bool,
        (∀ v ∈ vs, v ∈ W) → X ⊆ W → X.Nonempty → SpecIsSimpleTriangleFreeOn G W →
        SpecHasNoShortEvenCycleOn G W (es.length - 1) →
        (Disjoint X D → (G.bd X \ Multigraph.altHalf es parity).card ≤ 1) →
        (Disjoint X D → ∀ S ⊆ X, S.Nonempty → 3 ≤ (G.bd S).card) →
        (Disjoint X D → ∀ S ⊆ X, S.Nonempty → (G.bd S).card ≤ 3 → S.card = 1) →
        (Disjoint X D → ∀ U ∈ G.components ∅ (X \ vs.toFinset), 4 * (G.internalEdges U).card ≤ 5 * U.card) →
        (Disjoint X D → ∀ U ∈ G.components ∅ (X \ vs.toFinset), SpecHasNoShortEvenCycleOn G U 64) →
        (X ∩ D).Nonempty

def laminarNonemptyCardLeStmt : Prop :=
  ∀ {α : Type} [DecidableEq α] (D : Finset α) (ℱ : Finset (Finset α)),
    (∀ S ∈ ℱ, S ⊆ D) → (∀ S ∈ ℱ, S.Nonempty) → IsLaminar ℱ → ℱ.card ≤ 2 * D.card

def witnessMarkUnionsLaminarAndSameStmt : Prop :=
  ∀ {n a : ℕ} (D : Finset (Fin n)) (X0 X1 : Fin a → Finset (Fin n)),
    (∀ i, (X0 i ∩ D).Nonempty) →
    (∀ i, (X1 i ∩ D).Nonempty) →
    (∀ i j : Fin a, i ≠ j → ((X0 i ∪ X1 i) ∩ (X0 j ∪ X1 j)).Nonempty →
      ((∀ s : Bool, let Xs := if s then X1 i else X0 i; (X0 j ∪ X1 j ⊂ Xs) ∨ Disjoint (X0 j ∪ X1 j) Xs) ∧
       ((X0 j ∪ X1 j ⊂ X0 i) ∨ (X0 j ∪ X1 j ⊂ X1 i))) ∨
      ((∀ s : Bool, let Xs := if s then X1 j else X0 j; (X0 i ∪ X1 i ⊂ Xs) ∨ Disjoint (X0 i ∪ X1 i) Xs) ∧
       ((X0 i ∪ X1 i ⊂ X0 j) ∨ (X0 i ∪ X1 i ⊂ X1 j)))) →
    let A (i : Fin a) := (X0 i ∩ D) ∪ (X1 i ∩ D)
    let ℱ : Finset (Finset (Fin n)) := Finset.univ.image A
    IsLaminar ℱ ∧ ℱ.card ≤ 2 * D.card ∧
    (∀ S ∈ ℱ,
      let grp := Finset.univ.filter (fun i : Fin a => A i = S)
      (∀ i ∈ grp, ∀ j ∈ grp, i ≠ j →
        ((X0 i ∪ X1 i ⊂ X0 j) ∧ (X0 i ∪ X1 i ⊂ X1 j)) ∨
        ((X0 j ∪ X1 j ⊂ X0 i) ∧ (X0 j ∪ X1 j ⊂ X1 i))) ∧
      (∀ i ∈ grp, ∀ j ∈ grp, (X0 j ∪ X1 j).card < (X0 i ∪ X1 i).card →
        X0 i ∩ D = S ∧ X1 i ∩ D = S ∧ X0 j ⊂ X0 i))

def boundedInterfaceLe19Stmt : Prop :=
  ∀ {n m : ℕ} (G : Multigraph n m), G.IsCubic →
    ∀ (H W_avail X0 X1 : Finset (Fin n)) (vs : List (Fin n)) (es : List (Fin m)),
      G.IsSimpleEvenCycle vs es → X0 ⊆ H → X1 ⊆ H →
      (∀ v ∈ vs, v ∈ W_avail) → symmDiff X0 X1 ⊆ W_avail →
      SpecIsSimpleTriangleFreeOn G W_avail →
      SpecHasNoShortEvenCycleOn G W_avail (es.length - 1) →
      (specInducedCut G H X0 \ Multigraph.altHalf es false).card ≤ 1 →
      (specInducedCut G H X1 \ Multigraph.altHalf es true).card ≤ 1 →
      specInducedCut G H (symmDiff X0 X1) = G.bd (symmDiff X0 X1) →
      (∀ U ∈ G.components ∅ (symmDiff X0 X1 \ vs.toFinset), 3 ≤ (G.bd U).card) →
      (∀ U ∈ G.components ∅ (symmDiff X0 X1 \ vs.toFinset), 4 * (G.internalEdges U).card ≤ 5 * U.card) →
      (specInducedCut G H X0).card ≤ 19 ∧ (specInducedCut G H X1).card ≤ 19

def layerPigeonholeAndLemProgressStmt : Prop :=
  (∀ {n m r b0 : ℕ} (G : Multigraph n m) (Z : Fin r → Finset (Fin n)),
    (∀ i j : Fin r, i.val < j.val → (Z i).card < (Z j).card) →
    (∀ i : Fin r, 1 ≤ (G.bd (Z i)).card ∧ (G.bd (Z i)).card ≤ b0) →
    (∀ (i j : Fin r) (b : ℕ) (pnI : SpecPortNumbering G (Z i) b) (pnJ : SpecPortNumbering G (Z j) b),
      1 ≤ b → b ≤ b0 → (Z i).card < (Z j).card →
      specShoreSignature G (Z i) pnI ≠ specShoreSignature G (Z j) pnJ) →
    r ≤ Q_bound b0) ∧
  (∀ {n a b0 : ℕ} (D : Finset (Fin n)) (A : Fin a → Finset (Fin n)),
    IsLaminar (Finset.univ.image A) → (∀ i, A i ⊆ D) → (∀ i, (A i).Nonempty) →
    (∀ S ∈ Finset.univ.image A, (Finset.univ.filter (fun i : Fin a => A i = S)).card ≤ Q_bound b0 + 2) →
    a ≤ 2 * (Q_bound b0 + 2) * D.card) ∧
  (∀ {n m : ℕ} (G : Multigraph n m), G.IsCubic →
    ∀ (Z U : Finset (Fin n)) (P : Finset (Finset (Fin n))),
      (P : Set (Finset (Fin n))).PairwiseDisjoint id →
      P.biUnion id = Finset.univ \ Z →
      4 * (G.internalEdges U).card ≤ 5 * U.card →
      ∀ (h k L a bCard : ℕ), 1 ≤ k →
        k * (G.internalEdges (Finset.univ \ Z) \ P.biUnion G.internalEdges).card ≤ n * h →
        Z.card ≤ 4 * bCard →
        n - U.card ≤ Z.card +
          ((Finset.univ \ Z).filter (fun v => ∃ H ∈ P, v ∈ H ∧ (G.incEdges v ∩ G.internalEdges H).card < 3)).card + L * a →
        a ≤ 2 * (Q_bound b0_param + 2) *
          ((Finset.univ \ Z).filter (fun v => ∃ H ∈ P, v ∈ H ∧ (G.incEdges v ∩ G.internalEdges H).card < 3)).card →
        28 * (1 + 2 * L * (Q_bound b0_param + 2)) * h ≤ k →
        n ≤ 56 * (1 + 3 * (1 + 2 * L * (Q_bound b0_param + 2))) * bCard)

def parallelNCRoundAndTreeDepthStmt : Prop :=
  (∀ (D : ℕ), 1 ≤ D → ∀ (M : ℕ → ℕ), (∀ t, D * M (t + 1) ≤ (D - 1) * M t) →
    M (D * (Nat.log 2 (M 0) + 1)) = 0) ∧
  (∀ (N : ℕ → ℕ), (∀ t, 5 * N (t + 1) ≤ 4 * N t) →
    N (5 * (Nat.log 2 (N 0) + 1)) = 0)

/-! ### Part 8: Section 3 Continuous Pairwise-Independent Residue Derandomizer (`Derandomizer`) -/

def continuousResidueMarginalsAndPairwiseStmt : Prop :=
  (∀ (q : ℝ), 0 ≤ q → q ≤ 1 → ∀ i : ℕ,
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, specResidueBitR q i x y = q) ∧
  (∀ (q₁ q₂ : ℝ), 0 ≤ q₁ → q₁ ≤ 1 → 0 ≤ q₂ → q₂ ≤ 1 → ∀ {i j : ℕ}, i ≠ j →
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      specResidueBitR q₁ i x y * specResidueBitR q₂ j x y = q₁ * q₂)

def continuousQuadraticExpectationStmt : Prop :=
  ∀ {r : ℕ} (Q : SpecQuadForm r) (q : Fin r → ℝ),
    (∀ i, 0 ≤ q i ∧ q i ≤ 1) →
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      Q.eval (fun i => specResidueBitR (q i) i.val x y) = Q.eval q

def divisionFreeResidueTestStmt : Prop :=
  ∀ {r : ℕ} (i : Fin r) (x y q : ℝ),
    0 ≤ x → x < 1 → 0 ≤ y → y < 1 → 0 ≤ q → q ≤ 1 →
    (Int.fract (y + ((i.val + 1 : ℕ) : ℝ) * x) < q ↔
      ∃ k : ℕ, k ≤ r + 1 ∧
        (k : ℝ) ≤ y + ((i.val + 1 : ℕ) : ℝ) * x ∧
        y + ((i.val + 1 : ℕ) : ℝ) * x < (k : ℝ) + q)

def commonDenomClearingStmt : Prop :=
  ∀ {r : ℕ} (D : Fin r → ℚ), (∀ i, D i ≠ 0) →
    ∀ (a : Fin r → ℚ) (b : Fin r → Fin r → ℚ),
      let prodD : ℚ := ∏ k : Fin r, D k
      let Delta : ℚ := ∏ k : Fin r, (D k) ^ 2
      let P : Fin r → ℚ := fun i => ∏ j ∈ Finset.univ.erase i, D j
      Delta * ((∑ i : Fin r, a i / D i) +
        ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j : Fin r => i.val < j.val),
          b i j / (D i * D j)) =
      (∑ i : Fin r, a i * (P i * prodD)) +
        ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j : Fin r => i.val < j.val),
          b i j * (P i * P j)

def residueBitConstantOnSegmentStmt : Prop :=
  ∀ {r : ℕ} (q : Fin r → ℝ), (∀ i, 0 ≤ q i ∧ q i ≤ 1) →
    ∀ (x₁ y₁ x₂ y₂ : ℝ),
      (0 < x₁ ∧ x₁ < 1) → (0 < y₁ ∧ y₁ < 1) →
      (0 < x₂ ∧ x₂ < 1) → (0 < y₂ ∧ y₂ < 1) →
      (∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
        let xt := (1 - t) * x₁ + t * x₂
        let yt := (1 - t) * y₁ + t * y₂
        ∀ (i : Fin r) (j : ℕ), j ≤ r + 1 →
          yt + ((i.val + 1 : ℕ) : ℝ) * xt ≠ (j : ℝ) ∧
          yt + ((i.val + 1 : ℕ) : ℝ) * xt ≠ (j : ℝ) + q i) →
      ∀ i : Fin r, specResidueBitR (q i) i.val x₁ y₁ = specResidueBitR (q i) i.val x₂ y₂

def existsSampleAttainingExpectationStmt : Prop :=
  ∀ {r : ℕ} (Q : SpecQuadForm r) (q : Fin r → ℝ), (∀ i, 0 ≤ q i ∧ q i ≤ 1) →
    ∀ {C : Type} [DecidableEq C] (cells : Finset C) (area : C → ℝ) (mid : C → ℝ × ℝ),
      (∀ c ∈ cells, 0 < area c) →
      (∑ c ∈ cells, area c = 1) →
      (∑ c ∈ cells, area c * Q.eval (fun i => specResidueBitR (q i) i.val (mid c).1 (mid c).2) =
        ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, Q.eval (fun i => specResidueBitR (q i) i.val x y)) →
      ∃ c ∈ cells, Q.eval q ≤ Q.eval (fun i => specResidueBitR (q i) i.val (mid c).1 (mid c).2)

/-! ### Part 9: Section 3 Prefix-Count Packing (`lem:pack`) & Weighted Walk DP (`ParallelPacking`) -/

def exclusionIncidenceIdentitiesStmt : Prop :=
  ∀ {u : ℕ} (desc : Finset (List Bool)) (fp : List Bool → Finset (Fin u))
    (B : Finset (Fin u)) (pref : List Bool) (i v : Fin u),
    specCountInc desc fp B pref i + specCountAvoid desc fp B pref {i} =
      specCountAvoid desc fp B pref ∅ ∧
    specCountIncPair desc fp B pref i v + specCountAvoid desc fp B pref {i} +
      specCountAvoid desc fp B pref {v} =
      specCountAvoid desc fp B pref ∅ + specCountAvoid desc fp B pref {i, v}

def packingLoadBoundStmt : Prop :=
  ∀ {u : ℕ} (desc : Finset (List Bool)) (fp : List Bool → Finset (Fin u))
    (B : Finset (Fin u)) (b d0 : ℕ), 0 < d0 →
    (∀ s ∈ desc, (fp s).card ≤ b) →
    (∀ v : Fin u, specCountInc desc fp B [] v ≤ d0) →
    ∀ I : Finset (Fin u), (∀ i ∈ I, d0 ≤ 2 * specCountInc desc fp B [] i) →
      ∀ v : Fin u,
        ∑ i ∈ I, (specCountIncPair desc fp B [] i v : ℚ) / (specCountInc desc fp B [] i : ℚ) ≤
          2 * (b : ℚ)

def thinningSurvivalAndExpectedScoreStmt : Prop :=
  (∀ {u : ℕ} (I : Finset (Fin u)) (U : Fin u → Finset (Fin u)),
    let Active := I.filter (fun i => (U i).Nonempty)
    let Keep := Active.filter (fun i => ∀ j ∈ I, j ≠ i → Disjoint (U i) (U j))
    let overlap : ℕ :=
      ∑ i ∈ I, ∑ j ∈ I.filter (fun j => i.val < j.val), (U i ∩ U j).card
    (Active.card : ℤ) - 2 * (overlap : ℤ) ≤ (Keep.card : ℤ)) ∧
  (∀ {u : ℕ} (desc : Finset (List Bool)) (fp : List Bool → Finset (Fin u))
    (B : Finset (Fin u)) (b d0 : ℕ), 1 ≤ b → 0 < d0 →
    (∀ s ∈ desc, (fp s).card ≤ b) →
    (∀ v : Fin u, specCountInc desc fp B [] v ≤ d0) →
    ∀ I : Finset (Fin u), (∀ i ∈ I, d0 ≤ 2 * specCountInc desc fp B [] i) →
      let rho : ℚ := 1 / (4 * (b : ℚ) ^ 2)
      let p_mem : Fin u → Fin u → ℚ := fun i v =>
        (specCountIncPair desc fp B [] i v : ℚ) / (specCountInc desc fp B [] i : ℚ)
      let expS : ℚ :=
        (∑ _i ∈ I, rho) -
        2 * (∑ i ∈ I, ∑ j ∈ I.filter (fun j => i.val < j.val),
          rho * rho * (∑ v : Fin u, p_mem i v * p_mem j v))
      (I.card : ℚ) / (8 * (b : ℚ) ^ 2) ≤ expS)

def bitFixingNonzeroBranchStmt : Prop :=
  ∀ {u : ℕ} (desc : Finset (List Bool)) (fp : List Bool → Finset (Fin u))
    (B : Finset (Fin u)) (s : List Bool) (i : Fin u),
    (∀ t ∈ desc, s.length < t.length) →
    0 < specCountInc desc fp B s i →
    ∀ bit : Bool,
      (specCountInc desc fp B (s ++ [true]) i = 0 → bit = false) →
      (specCountInc desc fp B (s ++ [true]) i = specCountInc desc fp B s i → bit = true) →
      0 < specCountInc desc fp B (s ++ [bit]) i

def weightedWalkDPAndK4WitnessStmt : Prop :=
  (∀ {n m : ℕ} (G : Multigraph n m) (allowStep : ℕ → Fin m → Bool) (wgt : ℕ → Fin m → ℕ)
    (start : Fin n) (len : ℕ) (w : Fin n),
    specWeightedWalkDP G allowStep wgt start len w =
      ((specAllowedWalksList G allowStep start len w).map (specWalkWeightSnoc wgt len)).sum) ∧
  (specK4Graph.IsPetersenClass ∧ specK4JointCertCount 2 = 2 ∧ specK4JointCertCount 4 = 2080)

/-! ### Part 10: Section 3 Deterministic MIS (`DeterministicMIS`) -/

def misGoodDegreeSumStmt : Prop :=
  ∀ {n : ℕ} (G : SpecMISGraph n) (V : Finset (Fin n)), 0 < G.activeEdgeSum V →
    let M := G.activeEdgeSum V / 2
    2 * M = G.activeEdgeSum V ∧
    2 * (∑ v ∈ V.filter (fun v => ¬ G.isGood V v), G.curDeg V v) < 3 * M ∧
    M < 2 * (∑ v ∈ V.filter (fun v => G.isGood V v), G.curDeg V v)

def misPrefixWeightWindowStmt : Prop :=
  ∀ ws : List ℚ, (∀ w ∈ ws, w ≤ 1 / 8) → (1 : ℚ) / 24 ≤ ws.sum →
    ∃ k ≤ ws.length, (1 : ℚ) / 24 ≤ (ws.take k).sum ∧ (ws.take k).sum ≤ 1 / 6

def misEstimatorLeIndicatorStmt : Prop :=
  ∀ {n : ℕ} (G : SpecMISGraph n) (V A : Finset (Fin n)) (Z : Fin n → ℕ),
    (∀ u, Z u = 0 ∨ Z u = 1) →
    let survives : Fin n → Prop := fun u => Z u = 1 ∧ ∀ w ∈ G.higher V u, Z w = 0
    let pairSum : ℤ :=
      ∑ u ∈ A, ∑ w ∈ A.filter (fun w => u.val < w.val), (Z u : ℤ) * (Z w : ℤ)
    let conflictSum : ℤ :=
      ∑ u ∈ A, ∑ w ∈ G.higher V u, (Z u : ℤ) * (Z w : ℤ)
    (∑ u ∈ A, (Z u : ℤ)) - pairSum - conflictSum ≤ if ∃ u ∈ A, survives u then 1 else 0

def misExpectedProgressStmt : Prop :=
  ∀ {n : ℕ} (G : SpecMISGraph n) (V : Finset (Fin n)),
    (∀ v ∈ V, 0 < G.curDeg V v) →
    ∀ A : Fin n → Finset (Fin n),
      (∀ v ∈ V, A v ⊆ V) →
      (∀ v ∈ V, G.isGood V v →
        let p : Fin n → ℝ := fun u => 1 / (8 * (G.curDeg V u : ℝ))
        (1 : ℝ) / 24 ≤ (∑ u ∈ A v, p u) ∧ (∑ u ∈ A v, p u) ≤ 1 / 6) →
      0 < G.activeEdgeSum V →
      let p : Fin n → ℝ := fun u => 1 / (8 * (G.curDeg V u : ℝ))
      let expH : Fin n → ℝ := fun v =>
        (∑ u ∈ A v, p u) -
        (∑ u ∈ A v, ∑ w ∈ (A v).filter (fun w => u.val < w.val), p u * p w) -
        (∑ u ∈ A v, ∑ w ∈ G.higher V u, p u * p w)
      (∀ v ∈ V, G.isGood V v → (1 : ℝ) / 32 ≤ expH v) ∧
      ((G.activeEdgeSum V / 2 : ℕ) : ℝ) / 64 ≤
        ∑ v ∈ V.filter (fun v => G.isGood V v), (G.curDeg V v : ℝ) * expH v

def misRoundIndependenceAndDecayStmt : Prop :=
  (∀ {n : ℕ} (G : SpecMISGraph n) (V : Finset (Fin n)) (A : Fin n → Finset (Fin n)),
    (∀ v ∈ V, A v ⊆ G.nbhd V v) →
    ∀ Z : Fin n → ℕ, (∀ u, Z u = 0 ∨ Z u = 1) →
      (let H : Fin n → ℤ := fun v =>
        (∑ u ∈ A v, (Z u : ℤ)) -
        (∑ u ∈ A v, ∑ w ∈ (A v).filter (fun w => u.val < w.val), (Z u : ℤ) * (Z w : ℤ)) -
        (∑ u ∈ A v, ∑ w ∈ G.higher V u, (Z u : ℤ) * (Z w : ℤ))
       ((G.activeEdgeSum V / 2 : ℕ) : ℤ) ≤
        64 * ∑ v ∈ V.filter (fun v => G.isGood V v), (G.curDeg V v : ℤ) * H v) →
      let S := V.filter (fun u => Z u = 1 ∧ ∀ w ∈ G.higher V u, Z w = 0)
      let rem := V.filter (fun v => v ∈ S ∨ ∃ u ∈ S, u ∈ G.adj v)
      let V' := V \ rem
      (∀ u ∈ S, ∀ w ∈ S, w ∉ G.adj u) ∧
      128 * (G.activeEdgeSum V' / 2) ≤ 127 * (G.activeEdgeSum V / 2)) ∧
  (2 * (127 : ℕ) ^ 128 < 128 ^ 128)

/-! ### Part 11: Section 3.1 Laminar 3-Edge-Cut Uncrossing & Theorem 1 WSPM (`LaminarWSPM`) -/

def threeCutUncrossingExactStmt : Prop :=
  ∀ {n m : ℕ} (G : Multigraph n m), G.IsPetersenClass →
    ∀ {u : Fin n} {S T : Finset (Fin n)},
      u ∉ S → u ∉ T → (G.bd S).card = 3 → (G.bd T).card = 3 → Crosses S T →
      let (U, W) := specUncrossPair S T
      u ∉ U ∧ u ∉ W ∧ (G.bd U).card = 3 ∧ (G.bd W).card = 3 ∧
      (∀ e : Fin m,
        (if e ∈ G.bd S then (1 : ℤ) else 0) + (if e ∈ G.bd T then 1 else 0) =
        (if e ∈ G.bd U then 1 else 0) + (if e ∈ G.bd W then 1 else 0)) ∧
      (∀ x : Fin m → ℤ, G.cutSumZ S x + G.cutSumZ T x = G.cutSumZ U x + G.cutSumZ W x)

def uncrossingReducesCrossingsStmt : Prop :=
  ∀ {α : Type} [DecidableEq α] (L : Finset (Finset α)), IsLaminar L →
    ∀ (S T : Finset α), T ∈ L → Crosses S T →
      let U := if Odd (S ∩ T).card then S ∩ T else S \ T
      let W := if Odd (S ∩ T).card then S ∪ T else T \ S
      (L.filter (Crosses U)).card < (L.filter (Crosses S)).card ∧
      (L.filter (Crosses W)).card < (L.filter (Crosses S)).card

def laminarCutEquationSpanStmt : Prop :=
  ∀ {n m : ℕ} (G : Multigraph n m), G.IsPetersenClass →
    ∀ (u : Fin n) (L : Finset (Finset (Fin n))),
      IsLaminar L →
      (∀ T ∈ L, u ∉ T ∧ (G.bd T).card = 3) →
      (∀ S : Finset (Fin n), u ∉ S → (G.bd S).card = 3 → (∀ T ∈ L, Compatible S T) → S ∈ L) →
      ∀ (x : Fin m → ℤ), (∀ T ∈ L, G.cutSumZ T x = 1) →
        ∀ S : Finset (Fin n), (G.bd S).card = 3 → G.cutSumZ S x = 1

def blockQuotientAndLaminarLiftStmt : Prop :=
  (∀ {n m : ℕ} (G : Multigraph n m), G.IsPetersenClass →
    ∀ (blocks : Finset (Finset (Fin n))),
      (∀ x : Fin n, ∃! B ∈ blocks, x ∈ B) →
      (∀ B ∈ blocks, B.Nonempty) →
      (∀ B ∈ blocks, (G.bd B).card = 3) →
      ∀ e_req : Fin m, (∀ B ∈ blocks, ¬ (G.u e_req ∈ B ∧ G.v e_req ∈ B)) →
        ∃ M_cross : Finset (Fin m),
          (∀ e ∈ M_cross, ∀ B ∈ blocks, ¬ (G.u e ∈ B ∧ G.v e ∈ B)) ∧
          e_req ∈ M_cross ∧ ∀ B ∈ blocks, (M_cross ∩ G.bd B).card = 1) ∧
  (∀ {n m : ℕ} (G : Multigraph n m), G.IsPetersenClass →
    ∀ (T_fam : Finset (Finset (Fin n))),
      IsLaminar T_fam →
      (∀ x : Fin n, ({x} : Finset (Fin n)) ∈ T_fam) →
      (∀ X ∈ T_fam, X ≠ Finset.univ → X.Nonempty ∧ (G.bd X).card = 3) →
      ∀ (X : Finset (Fin n)), X ∈ T_fam → X ≠ Finset.univ →
        ∀ (p : Fin m), p ∈ G.bd X →
          ∃ M_X : Finset (Fin m),
            M_X ⊆ G.internalEdges X ∧
            (∀ x ∈ X, ((insert p M_X).filter (fun e => G.incVertex e x)).card = 1) ∧
            (∀ T ∈ T_fam, T ⊆ X → ((insert p M_X) ∩ G.bd T).card = 1))

def theorem1UnconditionalWSPMPrescribedAndForbiddenStmt : Prop :=
  ∀ {n m : ℕ} (G : Multigraph n m), G.IsPetersenClass →
    ∀ e₀ : Fin m,
      (∃ M : Finset (Fin m), G.IsWSPM M ∧ e₀ ∈ M) ∧
      (∃ M : Finset (Fin m), G.IsWSPM M ∧ e₀ ∉ M)

def crossingMultigraphWSPMWitnessStmt : Prop :=
  let S : Finset (Fin 10) := {1, 2, 3}
  let T : Finset (Fin 10) := {1, 4, 5}
  let M : Finset (Fin 15) := {2, 3, 4, 9, 13}
  specCrossingMultigraph.IsPetersenClass ∧
  (specCrossingMultigraph.bd S).card = 3 ∧
  (specCrossingMultigraph.bd T).card = 3 ∧
  Crosses S T ∧
  specCrossingMultigraph.IsWSPM M

end PetersenNC.SpecGate
