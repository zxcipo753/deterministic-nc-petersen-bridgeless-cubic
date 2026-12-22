module

public import PetersenNC.Defs
public import PetersenNC.Basic
public import PetersenNC.ProgressWitness
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace PetersenNC

open Finset

/-!
# Section 2.3: Attachments to a Shortest Even Cycle & Lemma 3 (`lem:one`)

Formalizes the complete combinatorial structure of Section 2.3:
1. Attachment density (`eq:attach`): `3|U| - t - b = 2|E(U)| ≤ 5|U|/2` and `|U| ≤ 2(t + b)`,
   plus distinct attachment endpoints on `C` (`t ≤ ℓ`).
2. Three close attachments (`eq:triple`): parity pigeonhole on a tree of pairwise distance `≤ r`
   gives a simple even cycle of length `≤ r + 2 + ℓ/2`, impossible whenever `r + 2 < ℓ/2`.
3. Cyclic Euler-tour gap averaging (`eq:gaps`): `r ≤ 4(|U| - 1)/t ≤ 12` for `b ≤ 2, t ≥ 3`,
   proving **`ℓ ≥ 32 → t ≤ 2`**.
4. Chords & 2-edge ears (lines 618–638): parity characterization for `ℓ ≥ 8` and
   **uniqueness (`≤ 1` chord or 2-edge ear) for `ℓ ≥ 10`** (both interlacing and non-interlacing).
5. **Lemma 3 (`lem:one`)**: for `ℓ ≥ 10` and `b ≤ 1`, every clean irreducible attachment
   component `U` is a singleton with `t = 2, b = 1`!
-/

section AttachmentDensity

variable {n m : ℕ}

lemma mod_sub_eq_ite {a b L : ℕ} (ha : a < L) (hb : b < L) :
    (b + L - a) % L = if a ≤ b then b - a else b + L - a := by
  split_ifs with h
  · rw [show b + L - a = (b - a) + L by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
  · exact Nat.mod_eq_of_lt (by omega)

lemma mod_add_eq_ite {a b L : ℕ} (ha : a < L) (hb : b < L) :
    (a + b) % L = if a + b < L then a + b else a + b - L := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · conv_lhs => rw [show a + b = (a + b - L) + L by omega]
    rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)

/-- Cyclic offset subtraction helper: `((b + L - a) % L)` when both are expressed as offsets from `r`. -/
lemma mod_sub_of_offsets {r a b L : ℕ} (hr : r < L) (ha : a < L) (hb : b < L) :
    let oa := (a + L - r) % L
    let ob := (b + L - r) % L
    (b + L - a) % L = if oa ≤ ob then ob - oa else ob + L - oa := by
  intro oa ob
  have h1 : oa = if r ≤ a then a - r else a + L - r := mod_sub_eq_ite hr ha
  have h2 : ob = if r ≤ b then b - r else b + L - r := mod_sub_eq_ite hr hb
  have h3 : (b + L - a) % L = if a ≤ b then b - a else b + L - a := mod_sub_eq_ite ha hb
  rw [h3]; split_ifs at h1 h2 ⊢ <;> omega

/-- Section 2.3 (`eq:attach`): Attachment density identity and order bound!
If `U` is a clean vertex set (`deg_G(v) = 3` for all `v ∈ U`), disjoint from `V_C`,
with `t = |edgesBetween U V_C|` edges to `C`, `b = |bd U \ edgesBetween U V_C|`
exterior edges, and density `4 |E(U)| ≤ 5 |U|`, then:
- `3 |U| = 2 |E(U)| + t + b`
- `|U| ≤ 2 (t + b)`! -/
theorem attachment_density_bound {G : Multigraph n m} (hcubic : G.IsCubic)
    (U V_C : Finset (Fin n)) (hdisj : Disjoint U V_C)
    (hdens : 4 * (G.internalEdges U).card ≤ 5 * U.card) :
    let t := (G.edgesBetween U V_C).card
    let b := (G.bd U \ G.edgesBetween U V_C).card
    3 * U.card = 2 * (G.internalEdges U).card + t + b ∧
    U.card ≤ 2 * (t + b) := by
  intro t b
  have hsub : G.edgesBetween U V_C ⊆ G.bd U := by
    intro e he
    have hbet := (Finset.mem_filter.mp he).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hbet with ⟨huU, hvC⟩ | ⟨hvU, huC⟩
    · exact Or.inl ⟨huU, Finset.disjoint_right.mp hdisj hvC⟩
    · exact Or.inr ⟨hvU, Finset.disjoint_right.mp hdisj huC⟩
  have hbd_split : b + t = (G.bd U).card := Finset.card_sdiff_add_card_eq_card hsub
  have hdeg := induced_deg_sum_with_bd G Finset.univ U (Finset.subset_univ U)
  have hint_u : G.internalEdges Finset.univ = Finset.univ := by ext e; simp [Multigraph.internalEdges]
  have hcut_u : G.inducedCut Finset.univ U = G.bd U := by rw [Multigraph.inducedCut, hint_u, Finset.inter_univ]
  rw [hint_u, hcut_u] at hdeg
  have hsum3 : ∑ v ∈ U, (G.incEdges v ∩ Finset.univ).card = 3 * U.card := by
    calc ∑ v ∈ U, (G.incEdges v ∩ Finset.univ).card
        = ∑ v ∈ U, (G.incEdges v).card := by simp
      _ = ∑ _v ∈ U, 3 := Finset.sum_congr rfl fun v _ => hcubic v
      _ = 3 * U.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- Every vertex on a simple cycle `C = (vs, es)` in a cubic graph has AT MOST ONE
incident edge outside `es`! Consequently, all `t` attachment edges from `U` (`Disjoint U V(C)`)
have pairwise distinct endpoints on `C` and `t ≤ ℓ`! -/
theorem cycle_vertex_at_most_one_off_edge {G : Multigraph n m} (hcubic : G.IsCubic)
    {vs : List (Fin n)} {es : List (Fin m)} (hcyc : G.IsSimpleCycle vs es) :
    ∀ v ∈ vs, ((G.incEdges v) \ es.toFinset).card ≤ 1 := by
  intro v hv
  obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hv
  let L := es.length
  have hvl : vs.length = L := hcyc.2.1.symm
  have hL2 : 2 ≤ L := by have := hcyc.1; omega
  have hi_lt : idx.val < L := by rw [← hvl]; exact idx.isLt
  let prev := (idx.val + L - 1) % L
  have hp_lt : prev < L := Nat.mod_lt _ (by omega)
  have hp_val : prev = if idx.val = 0 then L - 1 else idx.val - 1 := by
    dsimp only [prev]
    split_ifs with h0
    · rw [h0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
    · rw [show idx.val + L - 1 = (idx.val - 1) + L by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  let e1 := es.get ⟨idx.val, hi_lt⟩
  let e2 := es.get ⟨prev, hp_lt⟩
  have he12 : e1 ≠ e2 := fun heq => by
    have hinj := congrArg Fin.val (List.nodup_iff_injective_get.mp hcyc.2.2.2.1 heq)
    dsimp only at hinj
    split_ifs at hp_val <;> omega
  have he1_in : e1 ∈ G.incEdges v ∩ es.toFinset := by
    refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      List.mem_toFinset.mpr (List.get_mem _ _)⟩
    have hj := hcyc.2.2.2.2 idx.val (by omega) hi_lt
    rw [hidx] at hj
    exact (joins_iff_inc_other.mp hj).1
  have he2_in : e2 ∈ G.incEdges v ∩ es.toFinset := by
    refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      List.mem_toFinset.mpr (List.get_mem _ _)⟩
    have hj := hcyc.2.2.2.2 prev (by omega) hp_lt
    have hmod : (prev + 1) % vs.length = idx.val := by
      have h' : (prev + 1) % L = idx.val := by
        rw [hp_val]; split_ifs with h0
        · rw [show L - 1 + 1 = L by omega, Nat.mod_self, h0]
        · rw [show idx.val - 1 + 1 = idx.val by omega]; exact Nat.mod_eq_of_lt hi_lt
      rwa [← hvl] at h'
    have hget : vs.get ⟨(prev + 1) % vs.length, Nat.mod_lt _ (by omega)⟩ = v := by
      rw [← hidx]; congr 1; exact Fin.ext hmod
    rw [hget] at hj
    exact (joins_iff_inc_other.mp (joins_symm.mp hj)).1
  have hsub : ({e1, e2} : Finset (Fin m)) ⊆ G.incEdges v ∩ es.toFinset :=
    Finset.insert_subset_iff.mpr ⟨he1_in, Finset.singleton_subset_iff.mpr he2_in⟩
  have hge2 : 2 ≤ (G.incEdges v ∩ es.toFinset).card := by
    have := Finset.card_le_card hsub; rwa [Finset.card_pair he12] at this
  have hsplit := Finset.card_sdiff_add_card_inter (G.incEdges v) es.toFinset
  have hdeg3 : (G.incEdges v).card = 3 := hcubic v
  omega

/-- Distinct attachment endpoints on `C`: the map sending each attachment edge
`e ∈ G.edgesBetween U vs.toFinset` to its cycle endpoint is INJECTIVE, and `t ≤ es.length`! -/
theorem attachment_ends_distinct {G : Multigraph n m} (hcubic : G.IsCubic)
    {vs : List (Fin n)} {es : List (Fin m)} (hcyc : G.IsSimpleCycle vs es)
    (U : Finset (Fin n)) (hdisj : Disjoint U vs.toFinset) :
    (∀ e₁ ∈ G.edgesBetween U vs.toFinset, ∀ e₂ ∈ G.edgesBetween U vs.toFinset,
      ∀ c ∈ vs.toFinset, G.incVertex e₁ c → G.incVertex e₂ c → e₁ = e₂) ∧
    (G.edgesBetween U vs.toFinset).card ≤ es.length := by
  have hnot_es : ∀ e ∈ G.edgesBetween U vs.toFinset, e ∉ es.toFinset := by
    intro e he hes
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hes)
    have hj := hcyc.2.2.2.2 idx.val (by rw [← hcyc.2.1]; exact idx.isLt) idx.isLt
    rw [hidx] at hj
    have h1 := List.mem_toFinset.mpr (List.get_mem vs ⟨idx.val, by rw [← hcyc.2.1]; exact idx.isLt⟩)
    have h2 := List.mem_toFinset.mpr (List.get_mem vs ⟨(idx.val + 1) % vs.length, Nat.mod_lt _ (by have := hcyc.1; omega)⟩)
    have hboth : G.u e ∈ vs.toFinset ∧ G.v e ∈ vs.toFinset := by
      rcases hj with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> [exact ⟨hu.symm ▸ h1, hv.symm ▸ h2⟩; exact ⟨hu.symm ▸ h2, hv.symm ▸ h1⟩]
    rcases (Finset.mem_filter.mp he).2 with ⟨huU, _⟩ | ⟨hvU, _⟩
    · exact Finset.disjoint_left.mp hdisj huU hboth.1
    · exact Finset.disjoint_left.mp hdisj hvU hboth.2
  have hinj : ∀ e₁ ∈ G.edgesBetween U vs.toFinset, ∀ e₂ ∈ G.edgesBetween U vs.toFinset,
      ∀ c ∈ vs.toFinset, G.incVertex e₁ c → G.incVertex e₂ c → e₁ = e₂ := by
    intro e₁ he1 e₂ he2 c hc hinc1 hinc2
    have hle1 := cycle_vertex_at_most_one_off_edge hcubic hcyc c (List.mem_toFinset.mp hc)
    have hm1 : e₁ ∈ G.incEdges c \ es.toFinset :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc1⟩, hnot_es e₁ he1⟩
    have hm2 : e₂ ∈ G.incEdges c \ es.toFinset :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc2⟩, hnot_es e₂ he2⟩
    exact Finset.card_le_one.mp hle1 e₁ hm1 e₂ hm2
  refine ⟨hinj, ?_⟩
  let endOnC (e : Fin m) : Fin n := if G.u e ∈ vs.toFinset then G.u e else G.v e
  have hcard : (G.edgesBetween U vs.toFinset).card ≤ vs.toFinset.card := by
    refine Finset.card_le_card_of_injOn endOnC ?_ ?_
    · intro e he
      rcases (Finset.mem_filter.mp he).2 with ⟨huU, hvC⟩ | ⟨_, huC⟩
      · have hu_nC : G.u e ∉ vs.toFinset := Finset.disjoint_left.mp hdisj huU
        simp only [Finset.mem_coe, endOnC, hu_nC, ↓reduceIte, hvC]
      · simp only [Finset.mem_coe, endOnC, huC, ↓reduceIte]
    · intro e₁ he1 e₂ he2 heq
      have h1 : endOnC e₁ ∈ vs.toFinset ∧ G.incVertex e₁ (endOnC e₁) := by
        rcases (Finset.mem_filter.mp he1).2 with ⟨huU, hvC⟩ | ⟨_, huC⟩
        · have hu_nC : G.u e₁ ∉ vs.toFinset := Finset.disjoint_left.mp hdisj huU
          simp only [endOnC, hu_nC, ↓reduceIte, hvC, incVertex_v, and_self]
        · simp only [endOnC, huC, ↓reduceIte, incVertex_u, and_self]
      have h2 : G.incVertex e₂ (endOnC e₂) := by
        rcases (Finset.mem_filter.mp he2).2 with ⟨huU, _⟩ | ⟨_, huC⟩
        · have hu_nC : G.u e₂ ∉ vs.toFinset := Finset.disjoint_left.mp hdisj huU
          simp only [endOnC, hu_nC, ↓reduceIte, incVertex_v]
        · simp only [endOnC, huC, ↓reduceIte, incVertex_u]
      exact hinj e₁ he1 e₂ he2 (endOnC e₁) h1.1 h1.2 (heq.symm ▸ h2)
  rw [List.toFinset_card_of_nodup hcyc.2.2.1, ← hcyc.2.1] at hcard
  exact hcard

end AttachmentDensity

/-! ### 1. Cycle Arc Gluing & Three Close Attachments (`eq:triple`) -/

section ThreeCloseAttachments

variable {n m : ℕ}

/-- Gluing a simple path `P = (pv, pe)` outside `C` (with endpoints joined by `eA`, `eB` to
distinct cycle vertices `vs[ia]`, `vs[ib]`, `ia ≠ ib`) with the SHORTER arc of an even cycle `C`
produces a simple cycle in `V_C ∪ pv` of length `pe.length + 2 + min((ib - ia) % ℓ, (ia - ib) % ℓ)`,
which is EVEN whenever `(pe.length + ia + ib)` is EVEN! -/
theorem glue_path_with_shorter_cycle_arc {G : Multigraph n m}
    {vs : List (Fin n)} {es : List (Fin m)} (hcyc : G.IsSimpleEvenCycle vs es)
    (pv : List (Fin n)) (pe : List (Fin m))
    (hp_len : pv.length = pe.length + 1)
    (hp_nd : pv.Nodup) (hpe_nd : pe.Nodup)
    (hp_disj : ∀ v ∈ pv, v ∉ vs)
    (hp_step : ∀ i (hi : i < pe.length),
      G.joins (pe.get ⟨i, hi⟩) (pv.get ⟨i, by omega⟩) (pv.get ⟨i + 1, by omega⟩))
    (ia ib : Fin vs.length) (hneq : ia ≠ ib)
    (eA eB : Fin m) (heAB : eA ≠ eB)
    (hjoA : G.joins eA (vs.get ia) (pv.get ⟨0, by omega⟩))
    (hjoB : G.joins eB (pv.get ⟨pe.length, by omega⟩) (vs.get ib))
    (hpar : Even (pe.length + ia.val + ib.val)) :
    ∃ (vs' : List (Fin n)) (es' : List (Fin m)),
      G.IsSimpleEvenCycle vs' es' ∧
      (∀ v ∈ vs', v ∈ vs ∨ v ∈ pv) ∧
      es'.length ≤ pe.length + 2 + es.length / 2 := by
  let L := es.length
  have hvl : vs.length = L := hcyc.1.2.1.symm
  have hL_even : Even L := by rw [← hvl]; exact hcyc.2.2
  have hL4 : 4 ≤ L := by have := hcyc.2.1; omega
  have hL_pos : 0 < L := by omega
  -- Compute the two cyclic arc lengths `dFwd = (ib - ia) % L` and `dBwd = (ia - ib) % L`.
  let dFwd := (ib.val + L - ia.val) % L
  let dBwd := (ia.val + L - ib.val) % L
  have hia_lt : ia.val < L := hvl ▸ ia.isLt
  have hib_lt : ib.val < L := hvl ▸ ib.isLt
  have hdFwd_ite : dFwd = if ia.val ≤ ib.val then ib.val - ia.val else ib.val + L - ia.val :=
    mod_sub_eq_ite hia_lt hib_lt
  have hdBwd_ite : dBwd = if ib.val ≤ ia.val then ia.val - ib.val else ia.val + L - ib.val :=
    mod_sub_eq_ite hib_lt hia_lt
  have hdFwd_pos : 1 ≤ dFwd := by
    have hne : ia.val ≠ ib.val := Fin.val_ne_of_ne hneq
    rw [hdFwd_ite]; split_ifs <;> omega
  have hdBwd_pos : 1 ≤ dBwd := by
    have hne : ia.val ≠ ib.val := Fin.val_ne_of_ne hneq
    rw [hdBwd_ite]; split_ifs <;> omega
  have hd_sum : dFwd + dBwd = L := by
    have hne : ia.val ≠ ib.val := Fin.val_ne_of_ne hneq
    rw [hdFwd_ite, hdBwd_ite]; split_ifs <;> omega
  have hglue_fwd : ∀ (iS iE : Fin vs.length) (qv : List (Fin n)) (qe : List (Fin m))
      (fS fE : Fin m)
      (hql : qv.length = qe.length + 1), qv.Nodup → qe.Nodup → (∀ v ∈ qv, v ∉ vs) →
      (∀ i (hi : i < qe.length), G.joins (qe.get ⟨i, hi⟩) (qv.get ⟨i, by omega⟩) (qv.get ⟨i + 1, by omega⟩)) →
      fS ≠ fE →
      G.joins fE (vs.get iE) (qv.get ⟨0, by omega⟩) →
      G.joins fS (qv.get ⟨qe.length, by omega⟩) (vs.get iS) →
      1 ≤ (iE.val + L - iS.val) % L →
      (iE.val + L - iS.val) % L ≤ L / 2 →
      Even (qe.length + iS.val + iE.val) →
      ∃ (vs' : List (Fin n)) (es' : List (Fin m)),
        G.IsSimpleEvenCycle vs' es' ∧
        (∀ v ∈ vs', v ∈ vs ∨ v ∈ qv) ∧
        es'.length ≤ qe.length + 2 + L / 2 := by
    intro iS iE qv qe fS fE hql hqnd hqend hqdisj hqst hfne hjoE hjoS hd1 hd_half hpar_q
    let d := (iE.val + L - iS.val) % L
    have hd_lt : d < L := Nat.mod_lt _ hL_pos
    have hiS : iS.val < L := hvl ▸ iS.isLt
    have hiE : iE.val < L := hvl ▸ iE.isLt
    have hmod_lt : ∀ m, m % L < vs.length := fun m => hvl.symm ▸ Nat.mod_lt m hL_pos
    let arcV : List (Fin n) := (List.range (d + 1)).map fun k => vs.get ⟨(iS.val + k) % L, hmod_lt _⟩
    let arcE : List (Fin m) := (List.range d).map fun k => es.get ⟨(iS.val + k) % L, Nat.mod_lt _ hL_pos⟩
    let vs' := arcV ++ qv
    let es' := arcE ++ [fE] ++ qe ++ [fS]
    have harcV_len : arcV.length = d + 1 := by simp [arcV]
    have harcE_len : arcE.length = d := by simp [arcE]
    have hvs'_len : vs'.length = d + 1 + qv.length := by simp [vs', harcV_len]
    have hes'_len : es'.length = d + 1 + qe.length + 1 := by simp [es', harcE_len]; omega
    have hlen_eq : vs'.length = es'.length := by omega
    have hd_par : Even (qe.length + d) := by
      rcases hL_even with ⟨half, hhalf⟩
      rcases hpar_q with ⟨p, hp⟩
      have hd_ite : d = if iS.val ≤ iE.val then iE.val - iS.val else iE.val + L - iS.val :=
        mod_sub_eq_ite hiS hiE
      by_cases h : iS.val ≤ iE.val
      · have hdeq : d = iE.val - iS.val := by rw [hd_ite]; simp only [h, ↓reduceIte]
        exact ⟨p - iS.val, by omega⟩
      · have hdeq : d = iE.val + L - iS.val := by rw [hd_ite]; simp only [h, ↓reduceIte]
        exact ⟨p + half - iS.val, by omega⟩
    have heven' : Even es'.length := by
      rcases hd_par with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
    have hge3 : 3 ≤ es'.length := by omega
    have harcV_nd : arcV.Nodup := by
      rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb heq
      rw [List.mem_range] at ha hb
      have hinj := congrArg Fin.val (List.nodup_iff_injective_get.mp hcyc.1.2.2.1 heq)
      dsimp only at hinj
      rw [mod_add_eq_ite hiS (by omega), mod_add_eq_ite hiS (by omega)] at hinj
      split_ifs at hinj <;> omega
    have hvs'_nd : vs'.Nodup := by
      rw [List.nodup_append]
      refine ⟨harcV_nd, hqnd, fun a ha b hb heq => ?_⟩
      subst heq
      rcases List.mem_map.mp ha with ⟨k, _, rfl⟩
      exact hqdisj _ hb (List.get_mem _ _)
    have harcE_nd : arcE.Nodup := by
      rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb heq
      rw [List.mem_range] at ha hb
      have hinj := congrArg Fin.val (List.nodup_iff_injective_get.mp hcyc.1.2.2.2.1 heq)
      dsimp only at hinj
      rw [mod_add_eq_ite hiS (by omega), mod_add_eq_ite hiS (by omega)] at hinj
      split_ifs at hinj <;> omega
    have h_arc_both_in_vs : ∀ e ∈ arcE, G.u e ∈ vs ∧ G.v e ∈ vs := by
      intro e he
      rcases List.mem_map.mp he with ⟨k, _, rfl⟩
      have hj := hcyc.1.2.2.2.2 ((iS.val + k) % L) (hmod_lt _) (Nat.mod_lt _ hL_pos)
      rcases hj with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
        exact ⟨by rw [hu]; exact List.get_mem _ _, by rw [hv]; exact List.get_mem _ _⟩
    have h_qe_both_in_qv : ∀ e ∈ qe, G.u e ∈ qv ∧ G.v e ∈ qv := by
      intro e he
      obtain ⟨k, hk⟩ := List.mem_iff_get.mp he
      have hj := hqst k.val k.isLt; rw [hk] at hj
      rcases hj with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
        exact ⟨by rw [hu]; exact List.get_mem _ _, by rw [hv]; exact List.get_mem _ _⟩
    have h_cross_not_arc : ∀ f, (∃ a ∈ vs, ∃ b ∈ qv, G.joins f a b) → f ∉ arcE := by
      rintro f ⟨a, _, b, hbq, hjo⟩ hf
      have ⟨hu, hv⟩ := h_arc_both_in_vs f hf
      rcases hjo with ⟨_, h1⟩ | ⟨h1, _⟩
      · exact hqdisj b hbq (h1 ▸ hv)
      · exact hqdisj b hbq (h1 ▸ hu)
    have h_cross_not_qe : ∀ f, (∃ a ∈ vs, ∃ b ∈ qv, G.joins f a b) → f ∉ qe := by
      rintro f ⟨a, hav, _, _, hjo⟩ hf
      have ⟨hu, hv⟩ := h_qe_both_in_qv f hf
      rcases hjo with ⟨h1, _⟩ | ⟨_, h1⟩
      · exact hqdisj a (h1 ▸ hu) hav
      · exact hqdisj a (h1 ▸ hv) hav
    have hfE_cr : ∃ a ∈ vs, ∃ b ∈ qv, G.joins fE a b := ⟨vs.get iE, List.get_mem _ _, qv.get ⟨0, by omega⟩, List.get_mem _ _, hjoE⟩
    have hfS_cr : ∃ a ∈ vs, ∃ b ∈ qv, G.joins fS a b := ⟨vs.get iS, List.get_mem _ _, qv.get ⟨qe.length, by omega⟩, List.get_mem _ _, joins_symm.mp hjoS⟩
    have harc_disj_qe : ∀ e ∈ arcE, e ∉ qe := fun e he1 he2 =>
      hqdisj (G.u e) (h_qe_both_in_qv e he2).1 (h_arc_both_in_vs e he1).1
    have hes'_nd : es'.Nodup := by
      dsimp only [es']
      rw [List.nodup_append, List.nodup_append, List.nodup_append]
      refine ⟨⟨⟨harcE_nd, List.nodup_singleton fE, fun a ha b hb heq => by
        rw [List.mem_singleton.mp hb] at heq; exact h_cross_not_arc fE hfE_cr (heq ▸ ha)⟩,
        hqend, fun a ha b hb heq => by
          subst heq
          rcases List.mem_append.mp ha with h1 | h2
          · exact harc_disj_qe a h1 hb
          · rw [List.mem_singleton.mp h2] at hb; exact h_cross_not_qe fE hfE_cr hb⟩,
        List.nodup_singleton fS, fun a ha b hb heq => by
          rw [List.mem_singleton.mp hb] at heq; rw [heq] at ha
          rcases List.mem_append.mp ha with ha1 | ha2
          · rcases List.mem_append.mp ha1 with h1 | h2
            · exact h_cross_not_arc fS hfS_cr h1
            · exact hfne (List.mem_singleton.mp h2)
          · exact h_cross_not_qe fS hfS_cr ha2⟩
    have hstep' : ∀ (k : ℕ) (hkv : k < vs'.length) (hk : k < es'.length),
        G.joins (es'.get ⟨k, hk⟩) (vs'.get ⟨k, hkv⟩)
          (vs'.get ⟨(k + 1) % vs'.length, Nat.mod_lt _ (by omega)⟩) := by
      intro k hkv hk
      by_cases hc1 : k < d
      · have he_k : es'.get ⟨k, hk⟩ = es.get ⟨(iS.val + k) % L, Nat.mod_lt _ hL_pos⟩ := by
          dsimp only [es']
          rw [list_get_append_left (by simp [harcE_len]; omega),
              list_get_append_left (by simp [harcE_len]; omega),
              list_get_append_left (by omega)]
          simp [arcE]
        have hmod : (k + 1) % vs'.length = k + 1 := Nat.mod_eq_of_lt (by omega)
        have hv_k : vs'.get ⟨k, hkv⟩ = vs.get ⟨(iS.val + k) % L, hmod_lt _⟩ := by
          dsimp only [vs']; rw [list_get_append_left (by omega)]; simp [arcV]
        have hv_k1 : vs'.get ⟨(k + 1) % vs'.length, Nat.mod_lt _ (by omega)⟩ =
            vs.get ⟨((iS.val + k) % L + 1) % vs.length, Nat.mod_lt _ (by omega)⟩ := by
          rw [show (⟨(k + 1) % vs'.length, _⟩ : Fin vs'.length) = ⟨k + 1, by omega⟩ from Fin.ext hmod]
          dsimp only [vs']; rw [list_get_append_left (by omega)]
          simp only [arcV, list_get_map, list_get_range]
          congr 1; apply Fin.ext
          change (iS.val + (k + 1)) % L = ((iS.val + k) % L + 1) % vs.length
          rw [show ((iS.val + k) % L + 1) % vs.length = ((iS.val + k) % L + 1) % L from congrArg (_ % ·) hvl,
              ← add_assoc]
          symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [he_k, hv_k, hv_k1]
        exact hcyc.1.2.2.2.2 ((iS.val + k) % L) (hmod_lt _) (Nat.mod_lt _ hL_pos)
      · by_cases hc2 : k = d
        · have he_k : es'.get ⟨k, hk⟩ = fE := by
            subst hc2; dsimp only [es']
            rw [list_get_append_left (by simp [harcE_len]),
                list_get_append_left (by simp [harcE_len]),
                list_get_append_right (by omega)]
            simp [harcE_len]
          have hmod : (k + 1) % vs'.length = k + 1 := Nat.mod_eq_of_lt (by omega)
          have hv_k : vs'.get ⟨k, hkv⟩ = vs.get iE := by
            dsimp only [vs']; rw [list_get_append_left (by omega)]
            simp only [arcV, list_get_map, list_get_range]
            congr 1; apply Fin.ext; dsimp only
            rw [hc2]; dsimp only [d]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show iS.val + (iE.val + L - iS.val) = iE.val + L by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hiE]
          have hv_k1 : vs'.get ⟨(k + 1) % vs'.length, Nat.mod_lt _ (by omega)⟩ = qv.get ⟨0, by omega⟩ := by
            rw [show (⟨(k + 1) % vs'.length, _⟩ : Fin vs'.length) = ⟨k + 1, by omega⟩ from Fin.ext hmod]
            dsimp only [vs']; rw [list_get_append_right (by omega)]
            congr 1; exact Fin.ext (by dsimp only; omega)
          rw [he_k, hv_k, hv_k1]; exact hjoE
        · by_cases hc3 : k < d + 1 + qe.length
          · let t := k - (d + 1)
            have ht_lt : t < qe.length := by omega
            have he_k : es'.get ⟨k, hk⟩ = qe.get ⟨t, ht_lt⟩ := by
              dsimp only [es']
              rw [list_get_append_left (by simp [harcE_len]; omega),
                  list_get_append_right (by simp [harcE_len]; omega)]
              congr 1; exact Fin.ext (by dsimp only [t]; simp [harcE_len])
            have hmod : (k + 1) % vs'.length = k + 1 := Nat.mod_eq_of_lt (by omega)
            have hv_k : vs'.get ⟨k, hkv⟩ = qv.get ⟨t, by omega⟩ := by
              dsimp only [vs']; rw [list_get_append_right (by omega)]
              congr 1; exact Fin.ext (by dsimp only [t]; omega)
            have hv_k1 : vs'.get ⟨(k + 1) % vs'.length, Nat.mod_lt _ (by omega)⟩ = qv.get ⟨t + 1, by omega⟩ := by
              rw [show (⟨(k + 1) % vs'.length, _⟩ : Fin vs'.length) = ⟨k + 1, by omega⟩ from Fin.ext hmod]
              dsimp only [vs']; rw [list_get_append_right (by omega)]
              congr 1; exact Fin.ext (by dsimp only [t]; omega)
            rw [he_k, hv_k, hv_k1]; exact hqst t ht_lt
          · have hk_eq : k = d + 1 + qe.length := by omega
            have he_k : es'.get ⟨k, hk⟩ = fS := by
              subst hk_eq; dsimp only [es']
              rw [list_get_append_right (by simp [harcE_len]; omega)]
              simp
            have hwrap : (k + 1) % vs'.length = 0 := by
              rw [show k + 1 = vs'.length by omega]; exact Nat.mod_self _
            have hv_k : vs'.get ⟨k, hkv⟩ = qv.get ⟨qe.length, by omega⟩ := by
              dsimp only [vs']; rw [list_get_append_right (by omega)]
              congr 1; exact Fin.ext (by dsimp only; omega)
            have hv_k1 : vs'.get ⟨(k + 1) % vs'.length, Nat.mod_lt _ (by omega)⟩ = vs.get iS := by
              rw [show (⟨(k + 1) % vs'.length, _⟩ : Fin vs'.length) = ⟨0, by omega⟩ from Fin.ext hwrap]
              dsimp only [vs']; rw [list_get_append_left (by omega)]
              simp only [arcV, list_get_map, list_get_range, add_zero]
              congr 1; exact Fin.ext (Nat.mod_eq_of_lt hiS)
            rw [he_k, hv_k, hv_k1]; exact hjoS
    have hge4 : 4 ≤ vs'.length := by rcases heven' with ⟨k, hk⟩; omega
    refine ⟨vs', es', ⟨⟨by omega, hlen_eq.symm, hvs'_nd, hes'_nd, hstep'⟩, hge4, by rwa [hlen_eq]⟩, ?_, by omega⟩
    intro v hv
    rcases List.mem_append.mp hv with ha | hb
    · rcases List.mem_map.mp ha with ⟨k, _, rfl⟩
      exact Or.inl (List.get_mem _ _)
    · exact Or.inr hb
  by_cases hdir : dFwd ≤ L / 2
  · obtain ⟨vs', es', hc', hs', hl'⟩ :=
      hglue_fwd ia ib pv.reverse pe.reverse eA eB (by simp; omega)
        (List.nodup_reverse.mpr hp_nd) (List.nodup_reverse.mpr hpe_nd)
        (fun v hv => hp_disj v (List.mem_reverse.mp hv))
        (fun i hi => by
          simp only [List.length_reverse] at hi
          have h1 : pe.reverse.get ⟨i, by simp only [List.length_reverse]; omega⟩ = pe.get ⟨pe.length - 1 - i, by omega⟩ :=
            list_get_reverse pe ⟨i, by simp only [List.length_reverse]; omega⟩
          have h2 : pv.reverse.get ⟨i, by simp only [List.length_reverse]; omega⟩ = pv.get ⟨pe.length - i, by omega⟩ := by
            simp only [list_get_reverse]; congr 1; exact Fin.ext (by dsimp only; omega)
          have h3 : pv.reverse.get ⟨i + 1, by simp only [List.length_reverse]; omega⟩ = pv.get ⟨pe.length - 1 - i, by omega⟩ := by
            simp only [list_get_reverse]; congr 1; exact Fin.ext (by dsimp only; omega)
          rw [h1, h2, h3]
          have hj := hp_step (pe.length - 1 - i) (by omega)
          have hidx : (⟨pe.length - 1 - i + 1, by omega⟩ : Fin pv.length) = ⟨pe.length - i, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx] at hj; exact joins_symm.mp hj)
        heAB
        (by
          have h0 : pv.reverse.get ⟨0, by simp only [List.length_reverse]; omega⟩ = pv.get ⟨pe.length, by omega⟩ := by
            simp only [list_get_reverse]; congr 1; exact Fin.ext (by dsimp only; omega)
          rw [h0]; exact joins_symm.mp hjoB)
        (by
          have hl : pv.reverse.get ⟨pe.reverse.length, by simp only [List.length_reverse]; omega⟩ = pv.get ⟨0, by omega⟩ := by
            simp only [list_get_reverse, List.length_reverse]; congr 1; exact Fin.ext (by dsimp only; omega)
          rw [hl]; exact joins_symm.mp hjoA)
        hdFwd_pos hdir (by simpa only [List.length_reverse] using hpar)
    refine ⟨vs', es', hc', fun v hv => ?_, by simpa only [List.length_reverse] using hl'⟩
    rcases hs' v hv with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (List.mem_reverse.mp h2)
  · have hdb_le : dBwd ≤ L / 2 := by rcases hL_even with ⟨half, hhalf⟩; omega
    have hpar_sw : Even (pe.length + ib.val + ia.val) := by
      rcases hpar with ⟨k, hk⟩; exact ⟨k, by omega⟩
    exact hglue_fwd ib ia pv pe eB eA hp_len hp_nd hpe_nd hp_disj hp_step heAB.symm hjoA hjoB
      hdBwd_pos hdb_le hpar_sw

/-- Section 2.3 (`eq:triple`): **Three Close Attachments Contradiction**!
Suppose `C = (vs, es)` is a shortest even cycle in `G[W]` (`HasNoShortEvenCycleOn G W (es.length - 1)`),
`U ⊆ W \ V(C)`, and there are 3 attachments `(a_k, e_k, i_k)` (`k : Fin 3`) with pairwise distinct
cycle positions `i_k` (and distinct attachment edges `e_k`), where each pair `(p, q)` (`p ≠ q`) is
connected inside `G[U]` by a simple path `(pv, pe)` of length `≤ r` whose parity equals
`depth(p) + depth(q) (mod 2)` (e.g., the unique tree path in any spanning tree `T` of `G[U]`!).
If **`2 * r + 4 < es.length`** (i.e. `r + 2 < ℓ / 2`), then `False`! -/
theorem three_close_attachments_impossible {G : Multigraph n m} {W U : Finset (Fin n)}
    {vs : List (Fin n)} {es : List (Fin m)}
    (hcyc : G.IsSimpleEvenCycle vs es)
    (hvsW : ∀ v ∈ vs, v ∈ W)
    (hUW : U ⊆ W) (hdisj : Disjoint U vs.toFinset)
    (hshort : HasNoShortEvenCycleOn G W (es.length - 1))
    (r : ℕ) (hr : 2 * r + 4 < es.length)
    (a : Fin 3 → Fin n) (e : Fin 3 → Fin m) (pos : Fin 3 → Fin vs.length)
    (depth : Fin 3 → ℕ)
    (hpos_inj : Function.Injective pos)
    (he_inj : Function.Injective e)
    (hjo : ∀ k : Fin 3, G.joins (e k) (vs.get (pos k)) (a k))
    (hpath : ∀ p q : Fin 3, p ≠ q →
      ∃ (pv : List (Fin n)) (pe : List (Fin m)) (_hlen : pv.length = pe.length + 1),
        pv.Nodup ∧ pe.Nodup ∧
        (∀ v ∈ pv, v ∈ U) ∧
        pv.get ⟨0, by omega⟩ = a p ∧ pv.get ⟨pe.length, by omega⟩ = a q ∧
        (∀ i (hi : i < pe.length), G.joins (pe.get ⟨i, hi⟩) (pv.get ⟨i, by omega⟩) (pv.get ⟨i + 1, by omega⟩)) ∧
        pe.length ≤ r ∧ Even (pe.length + depth p + depth q)) :
    False := by
  -- Pigeonhole on `(pos k + depth k) % 2 ∈ {0, 1}` across `k ∈ {0, 1, 2}`!
  let par (k : Fin 3) : ℕ := ((pos k).val + depth k) % 2
  have hpair : ∃ p q : Fin 3, p ≠ q ∧ par p = par q := by
    by_cases h01 : par 0 = par 1
    · exact ⟨0, 1, by decide, h01⟩
    · by_cases h02 : par 0 = par 2
      · exact ⟨0, 2, by decide, h02⟩
      · refine ⟨1, 2, by decide, ?_⟩
        have h0 : par 0 < 2 := Nat.mod_lt _ (by omega)
        have h1 : par 1 < 2 := Nat.mod_lt _ (by omega)
        have h2 : par 2 < 2 := Nat.mod_lt _ (by omega)
        omega
  obtain ⟨p, q, hpq, hpar_eq⟩ := hpair
  obtain ⟨pv, pe, hlen, hpnd, hpend, hpU, h0, hlast, hst, hle_r, hpar_d⟩ := hpath p q hpq
  have hpar_comb : Even (pe.length + (pos p).val + (pos q).val) := by
    rcases hpar_d with ⟨t, ht⟩
    dsimp only [par] at hpar_eq
    exact Nat.even_iff.mpr (by omega)
  have hjoA : G.joins (e p) (vs.get (pos p)) (pv.get ⟨0, by omega⟩) := by rw [h0]; exact hjo p
  have hjoB : G.joins (e q) (pv.get ⟨pe.length, by omega⟩) (vs.get (pos q)) := by
    rw [hlast]; exact joins_symm.mp (hjo q)
  obtain ⟨vs', es', hcyc', hsub', hlen'⟩ :=
    glue_path_with_shorter_cycle_arc hcyc pv pe hlen hpnd hpend
      (fun v hv hm => Finset.disjoint_left.mp hdisj (hpU v hv) (List.mem_toFinset.mpr hm))
      hst (pos p) (pos q) (fun h => hpq (hpos_inj h)) (e p) (e q) (fun h => hpq (he_inj h))
      hjoA hjoB hpar_comb
  have hvs'W : ∀ v ∈ vs', v ∈ W := fun v hv => by
    rcases hsub' v hv with h1 | h2
    · exact hvsW v h1
    · exact hUW (hpU v h2)
  have hgt := hshort vs' es' hvs'W hcyc'
  omega

end ThreeCloseAttachments

/-! ### 2. Euler-Tour Gap Averaging (`eq:gaps`) & `ℓ ≥ 32 → t ≤ 2` -/

section EulerTourGaps

variable {n m : ℕ}

/-- Section 2.3 (`eq:gaps`): Cyclic gap averaging!
For any `t ≥ 3` nonnegative integers `g : Fin t → ℕ` summing to `≤ S`, there exists
an index `k : Fin t` such that `g k + g ((k + 1) % t) ≤ 2 * S / t`!
In particular, with `S = 2 * (p - 1)` and `p ≤ 2 * (t + b)`, `b ≤ 2`, `t ≥ 3`:
`g k + g ((k + 1) % t) ≤ 4 * (p - 1) / t ≤ 12`! -/
theorem cyclic_gap_averaging (t S : ℕ) (ht : 3 ≤ t) (g : Fin t → ℕ)
    (hsum : ∑ k : Fin t, g k ≤ S) :
    ∃ k : Fin t, g k + g ⟨(k.val + 1) % t, Nat.mod_lt _ (by omega)⟩ ≤ 2 * S / t := by
  let nxt (k : Fin t) : Fin t := ⟨(k.val + 1) % t, Nat.mod_lt _ (by omega)⟩
  have hbij_nxt : Function.Bijective nxt := by
    refine ⟨fun a b hab => ?_, fun b => ?_⟩
    · have hval := congrArg Fin.val hab; dsimp only [nxt] at hval
      apply Fin.ext; have ha := a.isLt; have hb := b.isLt
      have h1 : (a.val + 1) % t = if a.val + 1 < t then a.val + 1 else 0 := by
        rw [mod_add_eq_ite ha (by omega : 1 < t)]; split_ifs <;> omega
      have h2 : (b.val + 1) % t = if b.val + 1 < t then b.val + 1 else 0 := by
        rw [mod_add_eq_ite hb (by omega : 1 < t)]; split_ifs <;> omega
      rw [h1, h2] at hval; split_ifs at hval <;> omega
    · refine ⟨⟨(b.val + t - 1) % t, Nat.mod_lt _ (by omega)⟩, Fin.ext ?_⟩
      dsimp only [nxt]; have hb := b.isLt
      have h1 : (b.val + t - 1) % t = if 1 ≤ b.val then b.val - 1 else b.val + t - 1 :=
        mod_sub_eq_ite (by omega : 1 < t) hb
      rw [h1]; split_ifs with h
      · rw [show b.val - 1 + 1 = b.val by omega]; exact Nat.mod_eq_of_lt hb
      · rw [show b.val + t - 1 + 1 = t by omega, Nat.mod_self]; omega
  have hsum_pair : ∑ k : Fin t, (g k + g (nxt k)) = 2 * ∑ k : Fin t, g k := by
    rw [Finset.sum_add_distrib]
    have hshift : ∑ k : Fin t, g (nxt k) = ∑ k : Fin t, g k :=
      Fintype.sum_bijective nxt hbij_nxt _ _ (fun _ => rfl)
    rw [hshift, two_mul]
  by_contra hno
  push Not at hno
  have hge : ∀ k : Fin t, 2 * S / t + 1 ≤ g k + g (nxt k) := fun k => hno k
  have htot : t * (2 * S / t + 1) ≤ ∑ k : Fin t, (g k + g (nxt k)) := by
    calc t * (2 * S / t + 1)
        = ∑ _k : Fin t, (2 * S / t + 1) := by simp
      _ ≤ ∑ k : Fin t, (g k + g (nxt k)) := Finset.sum_le_sum fun k _ => hge k
  have hdiv : 2 * S < t * (2 * S / t + 1) := by
    have := Nat.div_add_mod (2 * S) t
    have hmod : 2 * S % t < t := Nat.mod_lt _ (by omega)
    rw [mul_add, mul_one]; omega
  omega

/-- Exact arithmetic corollary (`eq:gaps`, lines 609–615):
for `p ≤ 2 * (t + b)`, `b ≤ 2`, `t ≥ 3`, we have `4 * (p - 1) / t ≤ 12`! -/
theorem eq_gaps_arithmetic (p t b : ℕ) (hb : b ≤ 2) (ht : 3 ≤ t) (hp : p ≤ 2 * (t + b)) :
    4 * (p - 1) / t ≤ 12 := by
  have hnum : 4 * (p - 1) ≤ 12 * t := by omega
  have hdiv : 4 * (p - 1) / t ≤ (12 * t) / t := Nat.div_le_div_right hnum
  rwa [Nat.mul_div_cancel 12 (by omega : 0 < t)] at hdiv

private def bfsSubVerts {G : Multigraph n m} {U : Finset (Fin n)} {x : Fin n} {r : ℕ}
    (T : BFSTree G U x r) : ℕ → Fin n → Finset (Fin n)
  | 0, v => {v}
  | fuel' + 1, v =>
      insert v ((U.filter fun c => c ≠ x ∧ T.parentV c = v).biUnion fun c => bfsSubVerts T fuel' c)

/-- Exact DFS Euler tour of a `BFSTree`: given any finite `BFSTree T` on `U` (`x ∈ U`),
there is a closed vertex list `tour` of length `2 * (U.card - 1) + 1` starting and ending at `x`
that visits EVERY vertex `v ∈ U`, where every consecutive step traverses an edge of `T.edges`!
Consequently, any sub-walk of length `d` in `tour` between `u` and `w` bounds their
unique simple tree-path distance in `T` by `d`! -/
theorem bfsTree_euler_tour_exists {G : Multigraph n m} {U : Finset (Fin n)} {x : Fin n} {r : ℕ}
    (T : BFSTree G U x r) :
    ∃ (tourV : List (Fin n)) (tourE : List (Fin m))
      (_htv : tourV.length = 2 * (U.card - 1) + 1)
      (_hte : tourE.length = 2 * (U.card - 1)),
      tourV.get ⟨0, by omega⟩ = x ∧
      tourV.get ⟨tourE.length, by omega⟩ = x ∧
      (∀ v ∈ U, v ∈ tourV) ∧
      (∀ f ∈ tourE, f ∈ T.edges) ∧
      (∀ i (hi : i < tourE.length),
        G.joins (tourE.get ⟨i, hi⟩) (tourV.get ⟨i, by omega⟩) (tourV.get ⟨i + 1, by omega⟩)) := by
  classical
  let children (v : Fin n) : Finset (Fin n) := U.filter fun c => c ≠ x ∧ T.parentV c = v
  have hchild_dist : ∀ v ∈ U, ∀ c ∈ children v, c ∈ U ∧ T.dist c = T.dist v + 1 := by
    intro v _ c hc
    have hcU := (Finset.mem_filter.mp hc).1
    have ⟨hcx, hpc⟩ := (Finset.mem_filter.mp hc).2
    obtain ⟨_, _, _, _, hd, _⟩ := T.hparent c hcU hcx
    rw [hpc] at hd
    exact ⟨hcU, by omega⟩
  let subVerts := bfsSubVerts T
  have hsub_in_U : ∀ fuel v, v ∈ U → subVerts fuel v ⊆ U := by
    intro fuel
    induction fuel with
    | zero => intro v hv; exact Finset.singleton_subset_iff.mpr hv
    | succ fuel' ih =>
        intro v hv
        refine Finset.insert_subset_iff.mpr ⟨hv, Finset.biUnion_subset.mpr fun c hc => ?_⟩
        exact ih c (hchild_dist v hv c hc).1
  have hsub_dist_ge : ∀ fuel v, v ∈ U → ∀ w ∈ subVerts fuel v, T.dist v ≤ T.dist w := by
    intro fuel
    induction fuel with
    | zero => intro v _ w hw; dsimp only [subVerts, bfsSubVerts] at hw; rw [Finset.mem_singleton.mp hw]
    | succ fuel' ih =>
        intro v hv w hw
        dsimp only [subVerts, bfsSubVerts] at hw
        rcases Finset.mem_insert.mp hw with rfl | hbi
        · exact le_rfl
        · rcases Finset.mem_biUnion.mp hbi with ⟨c, hc, hwc⟩
          have ⟨hcU, hdc⟩ := hchild_dist v hv c hc
          have := ih c hcU w hwc
          omega
  -- Every vertex `w ∈ subVerts fuel v` with `w ≠ v` has a unique child `c ∈ children v` containing `w`!
  -- Even simpler: prove `subVerts (r - T.dist v) v` equals `{w ∈ U | v ∈ (T.rootWalk (T.dist w) w).1}`!
  have hsub_iff : ∀ (fuel : ℕ) (v : Fin n), v ∈ U → r - T.dist v ≤ fuel →
      ∀ w, w ∈ subVerts fuel v ↔ w ∈ U ∧ v ∈ (T.rootWalk (T.dist w) w).1 := by
    intro fuel
    induction fuel with
    | zero =>
        intro v hv hfuel w
        have hdv_eq : T.dist v = r := by have := T.hdist_le v hv; omega
        simp only [subVerts, bfsSubVerts, Finset.mem_singleton]
        constructor
        · intro hwv; subst hwv
          refine ⟨hv, ?_⟩
          have h0 := (T.rootWalk_spec (T.dist w) w hv rfl).2.2.1
          have hm := List.get_mem (T.rootWalk (T.dist w) w).1 ⟨0, by have := (T.rootWalk_spec (T.dist w) w hv rfl).1; omega⟩
          rwa [h0] at hm
        · rintro ⟨hwU, hvw⟩
          have hspec := T.rootWalk_spec (T.dist w) w hwU rfl
          have hdw_le : T.dist w ≤ r := T.hdist_le w hwU
          obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hvw
          by_cases h0 : idx.val = 0
          · have hget0 : (T.rootWalk (T.dist w) w).1.get idx = w :=
              (congrArg (T.rootWalk (T.dist w) w).1.get (Fin.ext h0)).trans hspec.2.2.1
            exact (hidx.symm.trans hget0).symm
          · have hlt : idx.val < T.dist w ∨ idx.val = T.dist w := by omega
            rcases hlt with h | h
            · have hdi := hspec.2.2.2.2.2.1 idx.val h
              rw [hidx] at hdi; omega
            · have hgetl : (T.rootWalk (T.dist w) w).1.get idx = x :=
                (congrArg (T.rootWalk (T.dist w) w).1.get (Fin.ext h)).trans hspec.2.2.2.1
              have hvx : v = x := hidx.symm.trans hgetl
              subst hvx
              have hdw0 : T.dist w = 0 := by have := T.hdist_x; omega
              have := hspec.1; omega
    | succ fuel' ih =>
        intro v hv hfuel w
        simp only [subVerts, bfsSubVerts, Finset.mem_insert, Finset.mem_biUnion]
        constructor
        · rintro (hwv | ⟨c, hc, hwc⟩)
          · subst hwv; refine ⟨hv, ?_⟩
            have h0 := (T.rootWalk_spec (T.dist w) w hv rfl).2.2.1
            have hm := List.get_mem (T.rootWalk (T.dist w) w).1 ⟨0, by have := (T.rootWalk_spec (T.dist w) w hv rfl).1; omega⟩
            rwa [h0] at hm
          · have ⟨hcU, hdc⟩ := hchild_dist v hv c hc
            have ⟨hwU, hcw⟩ := (ih c hcU (by omega) w).mp hwc
            refine ⟨hwU, ?_⟩
            obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hcw
            have hspec := T.rootWalk_spec (T.dist w) w hwU rfl
            have hsuf := T.rootWalk_suffix_eq w hwU idx.val (by omega)
            have hcx : c ≠ x := (Finset.mem_filter.mp hc).2.1
            have hpc : T.parentV c = v := (Finset.mem_filter.mp hc).2.2
            obtain ⟨_, _, hpe, _, hdp, _⟩ := T.hparent c hcU hcx
            have hcw_eq : (T.rootWalk (T.dist w) w).1.get ⟨idx.val, by omega⟩ = c := hidx
            have hdrop := hsuf.1; rw [hcw_eq] at hdrop
            have hv_in_c : v ∈ (T.rootWalk (T.dist c) c).1 := by
              have hsucc : T.dist c = T.dist (T.parentV c) + 1 := by omega
              conv_lhs => rw [hsucc]
              dsimp only [BFSTree.rootWalk]; rw [hpe, hpc]
              refine List.mem_cons_of_mem c ?_
              have h0 := (T.rootWalk_spec (T.dist v) v hv rfl).2.2.1
              have hm := List.get_mem (T.rootWalk (T.dist v) v).1 ⟨0, by have := (T.rootWalk_spec (T.dist v) v hv rfl).1; omega⟩
              rwa [h0] at hm
            rw [← hdrop] at hv_in_c
            exact List.mem_of_mem_drop hv_in_c
        · rintro ⟨hwU, hvw⟩
          by_cases hwv : w = v
          · exact Or.inl hwv
          · right
            have hspec := T.rootWalk_spec (T.dist w) w hwU rfl
            obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hvw
            have hidx_pos : 0 < idx.val := by
              by_contra h0
              have h0' : idx.val = 0 := by omega
              have hget0 : (T.rootWalk (T.dist w) w).1.get idx = w :=
                (congrArg (T.rootWalk (T.dist w) w).1.get (Fin.ext h0')).trans hspec.2.2.1
              exact hwv (hget0.symm.trans hidx)
            let c := (T.rootWalk (T.dist w) w).1.get ⟨idx.val - 1, by omega⟩
            have hcU : c ∈ U := (hspec.2.2.2.2.1 c (List.get_mem _ _)).1
            have hsuf := T.rootWalk_suffix_eq w hwU (idx.val - 1) (by omega)
            have hj := hspec.2.2.2.2.2.2.2.2.2 (idx.val - 1) (by omega)
            have hget_next : (T.rootWalk (T.dist w) w).1.get ⟨idx.val - 1 + 1, by omega⟩ = v := by
              rw [← hidx]; congr 1; exact Fin.ext (by dsimp only; omega)
            rw [hget_next] at hj
            have hdc_pos : 0 < T.dist c := by
              have h1 : T.dist c = T.dist w - (idx.val - 1) := hspec.2.2.2.2.2.1 (idx.val - 1) (by omega)
              have h2 := hspec.1; have h3 := idx.isLt; omega
            have hcx : c ≠ x := fun h => by rw [h, T.hdist_x] at hdc_pos; omega
            have hpc : T.parentV c = v := by
              have hdrop := hsuf.1
              obtain ⟨_, _, hpe, _, hdp, _⟩ := T.hparent c hcU hcx
              have hsucc : T.dist c = T.dist (T.parentV c) + 1 := by omega
              have hrc : (T.rootWalk (T.dist c) c).1 = c :: (T.rootWalk (T.dist (T.parentV c)) (T.parentV c)).1 := by
                conv_lhs => rw [hsucc]
                dsimp only [BFSTree.rootWalk]; rw [hpe]
              have hget1 := congrArg (fun l => l[1]?) hdrop
              rw [hrc] at hget1
              simp only [List.getElem?_drop, List.getElem?_cons_succ] at hget1
              have h1l : (T.rootWalk (T.dist w) w).1[idx.val - 1 + 1]? = some v := by
                rw [List.getElem?_eq_getElem (by omega)]
                exact congrArg some hget_next
              have h1r : (T.rootWalk (T.dist (T.parentV c)) (T.parentV c)).1[0]? = some (T.parentV c) := by
                have hsp := T.rootWalk_spec (T.dist (T.parentV c)) (T.parentV c)
                  (T.hparent c hcU hcx).choose_spec.2.2.1 rfl
                rw [List.getElem?_eq_getElem (by omega)]
                exact congrArg some hsp.2.2.1
              rw [h1l, h1r] at hget1
              exact (Option.some.inj hget1).symm
            have hc_ch : c ∈ children v := Finset.mem_filter.mpr ⟨hcU, hcx, hpc⟩
            have hdc : T.dist c = T.dist v + 1 := (hchild_dist v hv c hc_ch).2
            exact ⟨c, hc_ch, (ih c hcU (by omega) w).mpr ⟨hwU, List.get_mem _ _⟩⟩
  have hsub_root : subVerts r x = U := by
    ext w
    rw [hsub_iff r x T.hx_mem (by rw [T.hdist_x]; omega)]
    simp only [and_iff_left_iff_imp]
    intro hwU
    have hl := (T.rootWalk_spec (T.dist w) w hwU rfl).2.2.2.1
    have hm := List.get_mem (T.rootWalk (T.dist w) w).1 ⟨T.dist w, by have := (T.rootWalk_spec (T.dist w) w hwU rfl).1; omega⟩
    rwa [hl] at hm
  have hsub_disj : ∀ (fuel : ℕ) (v : Fin n), v ∈ U → r - T.dist v ≤ fuel + 1 →
      v ∉ ((children v).biUnion fun c => subVerts fuel c) ∧
      ((children v : Set (Fin n)).PairwiseDisjoint (subVerts fuel)) := by
    intro fuel v hv hfuel
    refine ⟨fun hm => ?_, fun c₁ hc₁ c₂ hc₂ hne => ?_⟩
    · rcases Finset.mem_biUnion.mp hm with ⟨c, hc, hvc⟩
      have ⟨hcU, hdc⟩ := hchild_dist v hv c hc
      have := hsub_dist_ge fuel c hcU v hvc
      omega
    · show Disjoint (subVerts fuel c₁) (subVerts fuel c₂)
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      have ⟨hc1U, hdc1⟩ := hchild_dist v hv c₁ hc₁
      have ⟨hc2U, hdc2⟩ := hchild_dist v hv c₂ hc₂
      have ⟨hwU, h1⟩ := (hsub_iff fuel c₁ hc1U (by omega) w).mp hw1
      have ⟨_, h2⟩ := (hsub_iff fuel c₂ hc2U (by omega) w).mp hw2
      obtain ⟨i1, hi1⟩ := List.mem_iff_get.mp h1
      obtain ⟨i2, hi2⟩ := List.mem_iff_get.mp h2
      have hspec := T.rootWalk_spec (T.dist w) w hwU rfl
      have hlt1 : i1.val < T.dist w := by
        by_contra hge
        have heq : i1.val = T.dist w := by omega
        have hcx : c₁ = x := hi1.symm.trans ((congrArg (T.rootWalk (T.dist w) w).1.get (Fin.ext heq)).trans hspec.2.2.2.1)
        exact (Finset.mem_filter.mp hc₁).2.1 hcx
      have hlt2 : i2.val < T.dist w := by
        by_contra hge
        have heq : i2.val = T.dist w := by omega
        have hcx : c₂ = x := hi2.symm.trans ((congrArg (T.rootWalk (T.dist w) w).1.get (Fin.ext heq)).trans hspec.2.2.2.1)
        exact (Finset.mem_filter.mp hc₂).2.1 hcx
      have hd1 := hspec.2.2.2.2.2.1 i1.val hlt1; rw [hi1] at hd1
      have hd2 := hspec.2.2.2.2.2.1 i2.val hlt2; rw [hi2] at hd2
      have hi12 : i1 = i2 := Fin.ext (by omega)
      exact hne (hi1.symm.trans (hi12 ▸ hi2))
  -- Build Euler tour recursively on `fuel`:
  -- For each `v ∈ U` with `r - T.dist v ≤ fuel`, returns `(tv, te)` of length `2 * (|subVerts fuel v| - 1)`
  -- starting and ending at `v`, visiting all of `subVerts fuel v`!
  have hbuild : ∀ (fuel : ℕ) (v : Fin n), v ∈ U → r - T.dist v ≤ fuel →
      ∃ (tv : List (Fin n)) (te : List (Fin m))
        (_htv : tv.length = 2 * ((subVerts fuel v).card - 1) + 1)
        (_hte : te.length = 2 * ((subVerts fuel v).card - 1)),
        tv.get ⟨0, by omega⟩ = v ∧
        tv.get ⟨te.length, by omega⟩ = v ∧
        (∀ w ∈ subVerts fuel v, w ∈ tv) ∧
        (∀ f ∈ te, f ∈ T.edges) ∧
        (∀ i (hi : i < te.length),
          G.joins (te.get ⟨i, hi⟩) (tv.get ⟨i, by omega⟩) (tv.get ⟨i + 1, by omega⟩)) := by
    intro fuel
    induction fuel with
    | zero =>
        intro v _ _
        refine ⟨[v], [], by simp [subVerts, bfsSubVerts], by simp [subVerts, bfsSubVerts], rfl, rfl, ?_, by simp, fun i hi => by simp at hi⟩
        intro w hw; simp [subVerts, bfsSubVerts] at hw; simp [hw]
    | succ fuel' ih =>
        intro v hv hfuel
        have ⟨hv_not, hpair_disj⟩ := hsub_disj fuel' v hv hfuel
        have hloop : ∀ (S : Finset (Fin n)), S ⊆ children v →
            let subS := insert v (S.biUnion fun c => subVerts fuel' c)
            ∃ (tv : List (Fin n)) (te : List (Fin m))
              (_htv : tv.length = 2 * (subS.card - 1) + 1)
              (_hte : te.length = 2 * (subS.card - 1)),
              tv.get ⟨0, by omega⟩ = v ∧
              tv.get ⟨te.length, by omega⟩ = v ∧
              (∀ w ∈ subS, w ∈ tv) ∧
              (∀ f ∈ te, f ∈ T.edges) ∧
              (∀ i (hi : i < te.length),
                G.joins (te.get ⟨i, hi⟩) (tv.get ⟨i, by omega⟩) (tv.get ⟨i + 1, by omega⟩)) := by
          intro S
          induction S using Finset.induction_on with
          | empty =>
              intro _
              refine ⟨[v], [], by simp, by simp, rfl, rfl, by simp, by simp, fun i hi => by simp at hi⟩
          | insert c S' hcS' ihS =>
              intro hsub_ch
              have hc_ch : c ∈ children v := hsub_ch (Finset.mem_insert_self c S')
              have hS'_sub : S' ⊆ children v := (Finset.subset_insert c S').trans hsub_ch
              have ⟨hcU, hdc⟩ := hchild_dist v hv c hc_ch
              obtain ⟨tv0, te0, hl0v, hl0e, h0s, h0e, h0vis, h0T, h0st⟩ := ihS hS'_sub
              obtain ⟨tvc, tec, hlcv, hlce, hcs, hce, hcvis, hcT, hcst⟩ := ih c hcU (by omega)
              obtain ⟨ec, hecT, _, _, _, hjo_cv⟩ := T.hparent c hcU (Finset.mem_filter.mp hc_ch).2.1
              rw [(Finset.mem_filter.mp hc_ch).2.2] at hjo_cv
              -- Glue: `tv0 ++ tvc ++ [v]` and `te0 ++ [ec] ++ tec ++ [ec]`!
              let tv' := tv0 ++ tvc ++ [v]
              let te' := te0 ++ [ec] ++ tec ++ [ec]
              have hcard_new : (insert v ((insert c S').biUnion fun d => subVerts fuel' d)).card =
                  (insert v (S'.biUnion fun d => subVerts fuel' d)).card + (subVerts fuel' c).card := by
                have hv_notS' : v ∉ S'.biUnion fun d => subVerts fuel' d := fun hm =>
                  hv_not (Finset.biUnion_subset_biUnion_of_subset_left _ hS'_sub hm)
                have hv_notIns : v ∉ (insert c S').biUnion fun d => subVerts fuel' d := fun hm =>
                  hv_not (Finset.biUnion_subset_biUnion_of_subset_left _ hsub_ch hm)
                have hdisj_c : Disjoint (subVerts fuel' c) (S'.biUnion fun d => subVerts fuel' d) := by
                  rw [Finset.disjoint_biUnion_right]
                  intro d hd
                  exact hpair_disj hc_ch (hS'_sub hd) (fun heq => hcS' (heq ▸ hd))
                rw [Finset.card_insert_of_notMem hv_notIns, Finset.card_insert_of_notMem hv_notS',
                    Finset.biUnion_insert, Finset.card_union_of_disjoint hdisj_c]
                omega
              have hc_pos : 1 ≤ (subVerts fuel' c).card := by
                have hc_mem : c ∈ subVerts fuel' c := (hsub_iff fuel' c hcU (by omega) c).mpr
                  ⟨hcU, by
                    have h0 := (T.rootWalk_spec (T.dist c) c hcU rfl).2.2.1
                    have hm := List.get_mem (T.rootWalk (T.dist c) c).1 ⟨0, by have := (T.rootWalk_spec (T.dist c) c hcU rfl).1; omega⟩
                    rwa [h0] at hm⟩
                exact Finset.card_pos.mpr ⟨c, hc_mem⟩
              have hS'_pos : 1 ≤ (insert v (S'.biUnion fun d => subVerts fuel' d)).card :=
                Finset.card_pos.mpr ⟨v, Finset.mem_insert_self _ _⟩
              have htv'_len : tv'.length = 2 * ((insert v ((insert c S').biUnion fun d => subVerts fuel' d)).card - 1) + 1 := by
                simp only [tv', List.length_append, List.length_singleton, hl0v, hlcv]; omega
              have hte'_len : te'.length = 2 * ((insert v ((insert c S').biUnion fun d => subVerts fuel' d)).card - 1) := by
                simp only [te', List.length_append, List.length_singleton, hl0e, hlce]; omega
              refine ⟨tv', te', htv'_len, hte'_len, ?_, ?_, ?_, ?_, ?_⟩
              · dsimp only [tv']
                rw [list_get_append_left (by simp; omega), list_get_append_left (by omega)]
                exact h0s
              · dsimp only [tv']
                rw [list_get_append_right (by simp; omega)]
                simp
              · intro w hw
                simp only [Finset.mem_insert, Finset.biUnion_insert, Finset.mem_union] at hw
                dsimp only [tv']
                rcases hw with hwv | hwc | hwS'
                · subst hwv; exact List.mem_append_right _ (List.mem_singleton_self w)
                · exact List.mem_append_left _ (List.mem_append_right _ (hcvis w hwc))
                · exact List.mem_append_left _ (List.mem_append_left _ (h0vis w (Finset.mem_insert_of_mem hwS')))
              · intro f hf
                dsimp only [te'] at hf
                simp only [List.mem_append, List.mem_singleton] at hf
                rcases hf with ((h1 | rfl) | h2) | rfl
                · exact h0T f h1
                · exact hecT
                · exact hcT f h2
                · exact hecT
              · intro i hi
                by_cases h1 : i < te0.length
                · have he_i : te'.get ⟨i, hi⟩ = te0.get ⟨i, h1⟩ := by
                    dsimp only [te']
                    rw [list_get_append_left (by simp; omega), list_get_append_left (by simp; omega),
                        list_get_append_left h1]
                  have hv_i : tv'.get ⟨i, by omega⟩ = tv0.get ⟨i, by omega⟩ := by
                    dsimp only [tv']; rw [list_get_append_left (by simp; omega), list_get_append_left (by omega)]
                  have hv_i1 : tv'.get ⟨i + 1, by omega⟩ = tv0.get ⟨i + 1, by omega⟩ := by
                    dsimp only [tv']; rw [list_get_append_left (by simp; omega), list_get_append_left (by omega)]
                  rw [he_i, hv_i, hv_i1]; exact h0st i h1
                · by_cases h2 : i = te0.length
                  · have he_i : te'.get ⟨i, hi⟩ = ec := by
                      subst h2; dsimp only [te']
                      rw [list_get_append_left (by simp), list_get_append_left (by simp),
                          list_get_append_right le_rfl]
                      simp
                    have hv_i : tv'.get ⟨i, by omega⟩ = v := by
                      dsimp only [tv']; rw [list_get_append_left (by simp; omega), list_get_append_left (by omega)]
                      have : (⟨i, by omega⟩ : Fin tv0.length) = ⟨te0.length, by omega⟩ := Fin.ext h2
                      rw [this]; exact h0e
                    have hv_i1 : tv'.get ⟨i + 1, by omega⟩ = c := by
                      dsimp only [tv']; rw [list_get_append_left (by simp; omega), list_get_append_right (by omega)]
                      have : (⟨i + 1 - tv0.length, by omega⟩ : Fin tvc.length) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
                      rw [this]; exact hcs
                    rw [he_i, hv_i, hv_i1]; exact joins_symm.mp hjo_cv
                  · by_cases h3 : i < te0.length + 1 + tec.length
                    · let t := i - (te0.length + 1)
                      have ht_lt : t < tec.length := by omega
                      have he_i : te'.get ⟨i, hi⟩ = tec.get ⟨t, ht_lt⟩ := by
                        dsimp only [te']
                        rw [list_get_append_left (by simp; omega), list_get_append_right (by simp; omega)]
                        congr 1; exact Fin.ext (by dsimp only [t]; simp)
                      have hv_i : tv'.get ⟨i, by omega⟩ = tvc.get ⟨t, by omega⟩ := by
                        dsimp only [tv']; rw [list_get_append_left (by simp; omega), list_get_append_right (by omega)]
                        congr 1; exact Fin.ext (by dsimp only [t]; omega)
                      have hv_i1 : tv'.get ⟨i + 1, by omega⟩ = tvc.get ⟨t + 1, by omega⟩ := by
                        dsimp only [tv']; rw [list_get_append_left (by simp; omega), list_get_append_right (by omega)]
                        congr 1; exact Fin.ext (by dsimp only [t]; omega)
                      rw [he_i, hv_i, hv_i1]; exact hcst t ht_lt
                    · have hi_eq : i = te0.length + 1 + tec.length := by simp [te'] at hi; omega
                      have he_i : te'.get ⟨i, hi⟩ = ec := by
                        subst hi_eq; dsimp only [te']
                        rw [list_get_append_right (by simp; omega)]; simp
                      have hv_i : tv'.get ⟨i, by omega⟩ = c := by
                        dsimp only [tv']; rw [list_get_append_left (by simp; omega), list_get_append_right (by omega)]
                        have : (⟨i - tv0.length, by omega⟩ : Fin tvc.length) = ⟨tec.length, by omega⟩ := Fin.ext (by dsimp only; omega)
                        rw [this]; exact hce
                      have hv_i1 : tv'.get ⟨i + 1, by omega⟩ = v := by
                        dsimp only [tv']; rw [list_get_append_right (by simp; omega)]; simp
                      rw [he_i, hv_i, hv_i1]; exact hjo_cv
        simpa only [subVerts, bfsSubVerts, children] using hloop (children v) Finset.Subset.rfl
  simpa only [hsub_root] using hbuild r x T.hx_mem (by rw [T.hdist_x]; omega)

/-- Any walk `(wv, we)` in `T.edges` of length `L` between `u` and `w` can be shortcut
(erasing cycles by strong induction on `L`) to a simple path `(pv, pe)` in `T.edges`
between `u` and `w` of length `≤ L` AND with `Even (pe.length + T.dist u + T.dist w)`! -/
lemma bfsTree_walk_to_simple_path {G : Multigraph n m} {U : Finset (Fin n)} {x : Fin n} {r : ℕ}
    (T : BFSTree G U x r) :
    ∀ (L : ℕ) (wv : List (Fin n)) (we : List (Fin m)),
      we.length ≤ L → (_hlen : wv.length = we.length + 1) →
      (∀ v ∈ wv, v ∈ U) →
      (∀ f ∈ we, f ∈ T.edges) →
      (∀ i (hi : i < we.length), G.joins (we.get ⟨i, hi⟩) (wv.get ⟨i, by omega⟩) (wv.get ⟨i + 1, by omega⟩)) →
      ∃ (pv : List (Fin n)) (pe : List (Fin m)) (_hpl : pv.length = pe.length + 1),
        pv.Nodup ∧ pe.Nodup ∧
        (∀ v ∈ pv, v ∈ U) ∧
        pv.get ⟨0, by omega⟩ = wv.get ⟨0, by omega⟩ ∧
        pv.get ⟨pe.length, by omega⟩ = wv.get ⟨we.length, by omega⟩ ∧
        (∀ f ∈ pe, f ∈ T.edges) ∧
        (∀ i (hi : i < pe.length), G.joins (pe.get ⟨i, hi⟩) (pv.get ⟨i, by omega⟩) (pv.get ⟨i + 1, by omega⟩)) ∧
        pe.length ≤ we.length ∧
        Even (pe.length + T.dist (wv.get ⟨0, by omega⟩) + T.dist (wv.get ⟨we.length, by omega⟩)) := by
  -- Helper: every edge of `T.edges` flips `T.dist` parity by `±1`!
  have hstep_par : ∀ f ∈ T.edges, ∀ a b : Fin n, G.joins f a b →
      T.dist a + 1 = T.dist b ∨ T.dist b + 1 = T.dist a := by
    intro f hf a b hjo
    obtain ⟨v, hvB, hvx, hpe⟩ := T.hedges_eq f hf
    obtain ⟨e', _, hpe', _, hd, hjo'⟩ := T.hparent v hvB hvx
    have hee' : e' = f := Option.some.inj (hpe'.symm.trans hpe)
    subst hee'
    rcases hjo with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases hjo' with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
    · right; rw [hu1.symm.trans hu2, hv1.symm.trans hv2]; exact hd
    · left; rw [hu1.symm.trans hu2, hv1.symm.trans hv2]; exact hd
    · left; rw [hu1.symm.trans hu2, hv1.symm.trans hv2]; exact hd
    · right; rw [hu1.symm.trans hu2, hv1.symm.trans hv2]; exact hd
  have hpath_par : ∀ (pv : List (Fin n)) (pe : List (Fin m))
      (_hlen : pv.length = pe.length + 1), (∀ f ∈ pe, f ∈ T.edges) →
      (∀ i (hi : i < pe.length), G.joins (pe.get ⟨i, hi⟩) (pv.get ⟨i, by omega⟩) (pv.get ⟨i + 1, by omega⟩)) →
      Even (pe.length + T.dist (pv.get ⟨0, by omega⟩) + T.dist (pv.get ⟨pe.length, by omega⟩)) := by
    intro pv pe
    induction pe generalizing pv with
    | nil =>
        intro hlen _ _
        rcases pv with _ | ⟨a, _ | _⟩ <;> simp at hlen
        exact ⟨T.dist a, by simp⟩
    | cons e es ih =>
        intro hlen hT hst
        rcases pv with _ | ⟨a, pv'⟩; · simp at hlen
        rcases pv' with _ | ⟨b, rest⟩; · simp at hlen
        have hih := ih (b :: rest) (by simp only [List.length_cons] at hlen ⊢; omega)
          (fun f hf => hT f (List.mem_cons_of_mem _ hf))
          (fun i hi => by simpa using hst (i + 1) (by simp; omega))
        have hjo0 : G.joins e a b := by simpa using hst 0 (by simp)
        have hdp := hstep_par e (hT e List.mem_cons_self) a b hjo0
        rcases hih with ⟨k, hk⟩
        have hget_a : (a :: b :: rest).get ⟨0, by simp⟩ = a := rfl
        have hget_b : (b :: rest).get ⟨0, by simp⟩ = b := rfl
        have hget_last : (a :: b :: rest).get ⟨(e :: es).length, by simp only [List.length_cons] at hlen ⊢; omega⟩ =
            (b :: rest).get ⟨es.length, by simp only [List.length_cons] at hlen ⊢; omega⟩ := rfl
        rw [hget_b] at hk; rw [hget_a, hget_last]
        simp only [List.length_cons] at hk ⊢
        rcases hdp with h | h
        · exact ⟨k, by omega⟩
        · exact ⟨k + 1, by omega⟩
  have hpe_nd_of_pv : ∀ (pv : List (Fin n)) (pe : List (Fin m))
      (_hlen : pv.length = pe.length + 1), pv.Nodup →
      (∀ i (hi : i < pe.length), G.joins (pe.get ⟨i, hi⟩) (pv.get ⟨i, by omega⟩) (pv.get ⟨i + 1, by omega⟩)) →
      pe.Nodup := by
    intro pv pe hlen hpnd hst
    rw [List.nodup_iff_injective_get]
    intro i j heq
    by_contra hne
    have hj1 := hst i.val i.isLt
    have hj2 := hst j.val j.isLt
    rw [heq] at hj1
    rcases hj1 with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases hj2 with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
    · have h1 := congrArg Fin.val (List.nodup_iff_injective_get.mp hpnd (hu1.symm.trans hu2))
      exact hne (Fin.ext (by dsimp only at h1; omega))
    · have h1 := congrArg Fin.val (List.nodup_iff_injective_get.mp hpnd (hu1.symm.trans hu2))
      have h2 := congrArg Fin.val (List.nodup_iff_injective_get.mp hpnd (hv1.symm.trans hv2))
      dsimp only at h1 h2; omega
    · have h1 := congrArg Fin.val (List.nodup_iff_injective_get.mp hpnd (hu1.symm.trans hu2))
      have h2 := congrArg Fin.val (List.nodup_iff_injective_get.mp hpnd (hv1.symm.trans hv2))
      dsimp only at h1 h2; omega
    · have h1 := congrArg Fin.val (List.nodup_iff_injective_get.mp hpnd (hu1.symm.trans hu2))
      exact hne (Fin.ext (by dsimp only at h1; omega))
  intro L
  induction L with
  | zero =>
      intro wv we hL hlen hwU hT hst
      have he0 : we = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hL)
      subst he0
      rcases wv with _ | ⟨a, _ | _⟩ <;> simp at hlen
      exact ⟨[a], [], rfl, List.nodup_singleton a, List.nodup_nil, hwU, rfl, rfl, hT, hst, le_rfl,
        ⟨T.dist a, by simp⟩⟩
  | succ L ih =>
      intro wv we hL hlen hwU hT hst
      by_cases hnd : wv.Nodup
      · exact ⟨wv, we, hlen, hnd, hpe_nd_of_pv wv we hlen hnd hst, hwU, rfl, rfl, hT, hst, le_rfl,
          hpath_par wv we hlen hT hst⟩
      · -- Find `i < j` with `wv[i] = wv[j]` and splice out `(i, j]`!
        have hex : ∃ i j : Fin wv.length, i.val < j.val ∧ wv.get i = wv.get j := by
          rw [List.nodup_iff_injective_get] at hnd
          unfold Function.Injective at hnd
          push Not at hnd
          obtain ⟨i, j, heq, hne⟩ := hnd
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
          · exact ⟨i, j, h, heq⟩
          · exact ⟨j, i, h, heq.symm⟩
        obtain ⟨i, j, hij, heq⟩ := hex
        let wv' := wv.take i.val ++ wv.drop j.val
        let we' := we.take i.val ++ we.drop j.val
        have hwe'_len : we'.length = i.val + (we.length - j.val) := by
          simp [we', Nat.min_eq_left (by omega : i.val ≤ we.length)]
        have hwv'_len : wv'.length = we'.length + 1 := by
          simp only [wv', List.length_append, List.length_take, List.length_drop,
            Nat.min_eq_left (by omega : i.val ≤ wv.length)]; omega
        have hst' : ∀ k (hk : k < we'.length),
            G.joins (we'.get ⟨k, hk⟩) (wv'.get ⟨k, by omega⟩) (wv'.get ⟨k + 1, by omega⟩) := by
          intro k hk
          by_cases hki : k < i.val
          · have he_k : we'.get ⟨k, hk⟩ = we.get ⟨k, by omega⟩ := by
              dsimp only [we']; rw [list_get_append_left (by simp; omega)]; simp
            have hv_k : wv'.get ⟨k, by omega⟩ = wv.get ⟨k, by omega⟩ := by
              dsimp only [wv']; rw [list_get_append_left (by simp; omega)]; simp
            have hv_k1 : wv'.get ⟨k + 1, by omega⟩ = wv.get ⟨k + 1, by omega⟩ := by
              by_cases hlast : k + 1 = i.val
              · dsimp only [wv']; rw [list_get_append_right (by simp; omega)]
                simp only [List.length_take, Nat.min_eq_left (by omega : i.val ≤ wv.length), list_get_drop]
                have h1 : (⟨j.val + (k + 1 - i.val), by omega⟩ : Fin wv.length) = j := Fin.ext (by dsimp only; omega)
                rw [h1, ← heq]; congr 1; exact Fin.ext (by dsimp only; exact hlast.symm)
              · dsimp only [wv']; rw [list_get_append_left (by simp; omega)]; simp
            rw [he_k, hv_k, hv_k1]; exact hst k (by omega)
          · have he_k : we'.get ⟨k, hk⟩ = we.get ⟨j.val + (k - i.val), by omega⟩ := by
              dsimp only [we']; rw [list_get_append_right (by simp; omega)]
              simp only [List.length_take, Nat.min_eq_left (by omega : i.val ≤ we.length), list_get_drop]
            have hv_k : wv'.get ⟨k, by omega⟩ = wv.get ⟨j.val + (k - i.val), by omega⟩ := by
              dsimp only [wv']; rw [list_get_append_right (by simp; omega)]
              simp only [List.length_take, Nat.min_eq_left (by omega : i.val ≤ wv.length), list_get_drop]
            have hv_k1 : wv'.get ⟨k + 1, by omega⟩ = wv.get ⟨j.val + (k - i.val) + 1, by omega⟩ := by
              dsimp only [wv']; rw [list_get_append_right (by simp; omega)]
              simp only [List.length_take, Nat.min_eq_left (by omega : i.val ≤ wv.length), list_get_drop]
              congr 1; exact Fin.ext (by dsimp only; omega)
            rw [he_k, hv_k, hv_k1]; exact hst (j.val + (k - i.val)) (by omega)
        have h0' : wv'.get ⟨0, by omega⟩ = wv.get ⟨0, by omega⟩ := by
          by_cases hi0 : i.val = 0
          · dsimp only [wv']; rw [list_get_append_right (by simp [hi0])]
            simp only [hi0, List.take_zero, List.length_nil, Nat.sub_zero, list_get_drop, add_zero]
            have : (⟨j.val, by omega⟩ : Fin wv.length) = j := Fin.ext rfl
            rw [this, ← heq]; congr 1; exact Fin.ext (by dsimp only; exact hi0)
          · dsimp only [wv']; rw [list_get_append_left (by simp; omega)]; simp
        have hlast' : wv'.get ⟨we'.length, by omega⟩ = wv.get ⟨we.length, by omega⟩ := by
          dsimp only [wv']; rw [list_get_append_right (by simp; omega)]
          simp only [List.length_take, Nat.min_eq_left (by omega : i.val ≤ wv.length), list_get_drop]
          congr 1; exact Fin.ext (by dsimp only; omega)
        obtain ⟨pv, pe, hpl, hpnd, hpend, hpU, hp0, hplst, hpT, hpst, hple, hppar⟩ :=
          ih wv' we' (by omega) hwv'_len
            (fun v hv => by
              rcases List.mem_append.mp hv with h1 | h2
              · exact hwU v (List.mem_of_mem_take h1)
              · exact hwU v (List.mem_of_mem_drop h2))
            (fun f hf => by
              rcases List.mem_append.mp hf with h1 | h2
              · exact hT f (List.mem_of_mem_take h1)
              · exact hT f (List.mem_of_mem_drop h2))
            hst'
        rw [h0'] at hp0 hppar; rw [hlast'] at hplst hppar
        exact ⟨pv, pe, hpl, hpnd, hpend, hpU, hp0, hplst, hpT, hpst, by omega, hppar⟩

private def walkVerts (G : Multigraph n m) : Fin n → List (Fin m) → List (Fin n)
  | a, [] => [a]
  | a, e :: es => a :: walkVerts G (G.otherEnd e a) es

/-- If `U` is connected in `G[U]` and `x ∈ U`, then `G.bfsBall ∅ U U.card {x} = U`. -/
lemma connected_bfsBall_eq {G : Multigraph n m} {U : Finset (Fin n)} {x : Fin n}
    (hxU : x ∈ U) (hU_conn : ∀ a ∈ U, ∀ c ∈ U, G.Reachable ∅ U a c) :
    G.bfsBall ∅ U U.card {x} = U := by
  classical
  ext y
  rw [mem_bfsBall_singleton_iff]
  constructor
  · rintro ⟨ws, hw, _⟩; exact isValidWalk_end_mem hw
  · intro hyU
    have hr := hU_conn x hxU y hyU
    have hex : ∃ k, ∃ ws : List (Fin m), G.IsValidWalk ∅ U x y ws ∧ ws.length = k :=
      ⟨hr.choose.length, hr.choose, hr.choose_spec, rfl⟩
    let k := Nat.find hex
    obtain ⟨ws, hw, hlen⟩ := Nat.find_spec hex
    have hkle : k ≤ U.card := by
      by_contra hgt
      have hv_len : ∀ a l, (walkVerts G a l).length = l.length + 1 := by
        intro a l; induction l generalizing a with
        | nil => rfl
        | cons e es ih => simp [walkVerts, ih]
      have hv_in : ∀ a l, G.IsValidWalk ∅ U a y l → ∀ z ∈ walkVerts G a l, z ∈ U := by
        intro a l; induction l generalizing a with
        | nil => intro hw' z hz; simp only [walkVerts, List.mem_singleton] at hz; rw [hz]; exact hw'.2
        | cons e es ih =>
            intro ⟨ha, _, _, hrest⟩ z hz
            rcases List.mem_cons.mp hz with rfl | hm
            · exact ha
            · exact ih _ hrest z hm
      have hnot_nd : ¬ (walkVerts G x ws).Nodup := by
        intro hnd
        have hsub : (walkVerts G x ws).toFinset ⊆ U := fun z hz => hv_in x ws hw z (List.mem_toFinset.mp hz)
        have hcard := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hnd, hv_len, hlen] at hcard
        omega
      have hcut : ∀ (a : Fin n) (l : List (Fin m)), G.IsValidWalk ∅ U a y l → ¬ (walkVerts G a l).Nodup →
          ∃ l', G.IsValidWalk ∅ U a y l' ∧ l'.length < l.length := by
        intro a l
        induction l generalizing a with
        | nil => intro _ hnd; exact absurd (List.nodup_singleton a) hnd
        | cons e es ih =>
            intro ⟨ha, hnd_e, hinc, hrest⟩ hnotnd
            rw [walkVerts, List.nodup_cons] at hnotnd
            push Not at hnotnd
            by_cases ha_in : a ∈ walkVerts G (G.otherEnd e a) es
            · have hdrop : ∀ (b : Fin n) (l2 : List (Fin m)), G.IsValidWalk ∅ U b y l2 → a ∈ walkVerts G b l2 →
                  ∃ l3, G.IsValidWalk ∅ U a y l3 ∧ l3.length ≤ l2.length := by
                intro b l2
                induction l2 generalizing b with
                | nil =>
                    intro hwl hm; simp only [walkVerts, List.mem_singleton] at hm; subst hm
                    exact ⟨[], hwl, le_rfl⟩
                | cons f fs ih2 =>
                    intro ⟨hb, hfnd, hfinc, hfrest⟩ hm
                    rcases List.mem_cons.mp hm with rfl | hm'
                    · exact ⟨f :: fs, ⟨hb, hfnd, hfinc, hfrest⟩, le_rfl⟩
                    · obtain ⟨l3, hl3, hle⟩ := ih2 _ hfrest hm'
                      exact ⟨l3, hl3, by simp; omega⟩
              obtain ⟨l3, hl3, hle⟩ := hdrop (G.otherEnd e a) es hrest ha_in
              exact ⟨l3, hl3, by simp; omega⟩
            · obtain ⟨es', hes', hlt'⟩ := ih (G.otherEnd e a) hrest (hnotnd ha_in)
              exact ⟨e :: es', ⟨ha, hnd_e, hinc, hes'⟩, by simp; omega⟩
      obtain ⟨ws', hws', hlt'⟩ := hcut x ws hw hnot_nd
      exact Nat.find_min hex (by omega : ws'.length < k) ⟨ws', hws', rfl⟩
    exact ⟨ws, hw, by omega⟩

/-- **Section 2.3 Main Large-Cycle Attachment Bound (`ℓ ≥ 32 → t ≤ 2`)**:
If `C = (vs, es)` is a shortest even cycle in `G[W]` of length `ℓ ≥ 32`, `U ⊆ W \ V(C)`
is a clean connected induced subgraph with `b ≤ 2` exterior edges and density `4|E(U)| ≤ 5|U|`,
then `U` has AT MOST TWO attachment edges to `C` (`t ≤ 2`)! -/
theorem large_cycle_at_most_two_attachments {G : Multigraph n m} (hcubic : G.IsCubic)
    {W U : Finset (Fin n)} {vs : List (Fin n)} {es : List (Fin m)}
    (hcyc : G.IsSimpleEvenCycle vs es) (hL32 : 32 ≤ es.length)
    (hvsW : ∀ v ∈ vs, v ∈ W) (hUW : U ⊆ W) (hdisj : Disjoint U vs.toFinset)
    (hshort : HasNoShortEvenCycleOn G W (es.length - 1))
    (hU_ne : U.Nonempty) (hU_conn : ∀ a ∈ U, ∀ c ∈ U, G.Reachable ∅ U a c)
    (hU_dens : 4 * (G.internalEdges U).card ≤ 5 * U.card)
    (hb : (G.bd U \ G.edgesBetween U vs.toFinset).card ≤ 2) :
    (G.edgesBetween U vs.toFinset).card ≤ 2 := by
  classical
  by_contra ht3
  push Not at ht3
  let attE := G.edgesBetween U vs.toFinset
  let t := attE.card
  have ht_ge3 : 3 ≤ t := ht3
  have ⟨_, hU_le⟩ := attachment_density_bound hcubic U vs.toFinset hdisj hU_dens
  have hb' : (G.bd U \ attE).card ≤ 2 := hb
  have hU_le' : U.card ≤ 2 * (t + 2) := by
    have h1 : U.card ≤ 2 * (t + (G.bd U \ attE).card) := hU_le
    omega
  obtain ⟨x, hxU⟩ := hU_ne
  have hball_eq : G.bfsBall ∅ U U.card {x} = U := connected_bfsBall_eq hxU hU_conn
  obtain ⟨T0⟩ := bfsTree_exists G U U.card x hxU
  have hT_U : G.bfsBall ∅ U U.card {x} = U := hball_eq
  rw [hT_U] at T0
  -- Obtain Euler tour of `T0` of length `2 * (|U| - 1)`!
  obtain ⟨tourV, tourE, htv_len, hte_len, ht0, htl, hvis, htT, htst⟩ := bfsTree_euler_tour_exists T0
  -- Map each attachment edge `e ∈ attE` to its first-visit index in `[0, tourE.length]`!
  let attU (e : Fin m) : Fin n := if G.u e ∈ U then G.u e else G.v e
  let attC (e : Fin m) : Fin n := if G.u e ∈ U then G.v e else G.u e
  have hatt_spec : ∀ e ∈ attE, attU e ∈ U ∧ attC e ∈ vs.toFinset ∧ G.joins e (attC e) (attU e) := by
    intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨huU, hvC⟩ | ⟨hvU, huC⟩
    · exact ⟨by simp only [attU, huU, ↓reduceIte], by simp only [attC, huU, ↓reduceIte, hvC],
        by simp only [attU, attC, huU, ↓reduceIte]; exact Or.inr ⟨rfl, rfl⟩⟩
    · have hu_nU : G.u e ∉ U := Finset.disjoint_right.mp hdisj huC
      exact ⟨by simp only [attU, hu_nU, ↓reduceIte, hvU], by simp only [attC, hu_nU, ↓reduceIte, huC],
        by simp only [attU, attC, hu_nU, ↓reduceIte]; exact Or.inl ⟨rfl, rfl⟩⟩
  have hfirst_ex : ∀ e ∈ attE, ∃ idx, ∃ h : idx < tourV.length, tourV.get ⟨idx, h⟩ = attU e := by
    intro e he
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp (hvis (attU e) (hatt_spec e he).1)
    exact ⟨idx.val, idx.isLt, hidx⟩
  let firstIdx (e : Fin m) : ℕ := if h : e ∈ attE then Nat.find (hfirst_ex e h) else 0
  have hfirst_lt : ∀ e ∈ attE, firstIdx e ≤ tourE.length := fun e he => by
    have := (Nat.find_spec (hfirst_ex e he)).1
    simp only [firstIdx, he, ↓reduceDIte]; omega
  have hfirst_get : ∀ (e : Fin m) (he : e ∈ attE), tourV.get ⟨firstIdx e, by have := hfirst_lt e he; omega⟩ = attU e := fun e he => by
    have hsp := (Nat.find_spec (hfirst_ex e he)).2
    have hfe : firstIdx e = Nat.find (hfirst_ex e he) := by simp only [firstIdx, he, ↓reduceDIte]
    have hfin : (⟨firstIdx e, by have := hfirst_lt e he; omega⟩ : Fin tourV.length) =
        ⟨Nat.find (hfirst_ex e he), (Nat.find_spec (hfirst_ex e he)).1⟩ := Fin.ext hfe
    rw [hfin]; exact hsp
  -- Sort the `t` attachment edges by `firstIdx e` via core `List.mergeSort`!
  let ord : List (Fin m) := attE.toList.mergeSort (fun e₁ e₂ => decide (firstIdx e₁ ≤ firstIdx e₂))
  have hord_perm : ord.Perm attE.toList := List.mergeSort_perm _ _
  have hord_len : ord.length = t := hord_perm.length_eq.trans (Finset.length_toList attE)
  have hord_nd : ord.Nodup := hord_perm.nodup_iff.mpr attE.nodup_toList
  have hord_mem : ∀ e, e ∈ ord ↔ e ∈ attE := fun e => hord_perm.mem_iff.trans Finset.mem_toList
  have hord_sorted : ord.Pairwise (fun e₁ e₂ => firstIdx e₁ ≤ firstIdx e₂) := by
    have hp := List.pairwise_mergeSort (le := fun e₁ e₂ => decide (firstIdx e₁ ≤ firstIdx e₂))
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at h1 h2 ⊢; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) attE.toList
    exact hp.imp fun h => decide_eq_true_eq.mp h
  have hord_mono : ∀ i j : Fin t, i.val ≤ j.val →
      firstIdx (ord.get ⟨i.val, by omega⟩) ≤ firstIdx (ord.get ⟨j.val, by omega⟩) := by
    intro i j hij
    rcases eq_or_lt_of_le hij with heq | hlt
    · have : (⟨i.val, by omega⟩ : Fin ord.length) = ⟨j.val, by omega⟩ := Fin.ext heq; rw [this]
    · exact List.pairwise_iff_get.mp hord_sorted ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hlt
  -- Define cyclic tour gaps `g : Fin t → ℕ`:
  -- for `k < t - 1`: `firstIdx (ord[k + 1]) - firstIdx (ord[k])`;
  -- for `k = t - 1`: `(tourE.length - firstIdx (ord[t - 1])) + firstIdx (ord[0])`!
  let idxOf (k : Fin t) : ℕ := firstIdx (ord.get ⟨k.val, by omega⟩)
  let g (k : Fin t) : ℕ :=
    if hk : k.val + 1 < t then idxOf ⟨k.val + 1, hk⟩ - idxOf k
    else (tourE.length - idxOf k) + idxOf ⟨0, by omega⟩
  have hg_sum : ∑ k : Fin t, g k = tourE.length := by
    -- Telescope `∑_{k < t - 1} (idxOf(k + 1) - idxOf(k)) = idxOf(t - 1) - idxOf(0)`!
    have htele : ∀ s (hs : s < t),
        ∑ k ∈ Finset.univ.filter (fun k : Fin t => k.val < s), g k = idxOf ⟨s, hs⟩ - idxOf ⟨0, by omega⟩ := by
      intro s
      induction s with
      | zero =>
          intro _
          have hemp : Finset.univ.filter (fun k : Fin t => k.val < 0) = ∅ := by ext k; simp
          rw [hemp, Finset.sum_empty, Nat.sub_self]
      | succ s ih =>
          intro hs
          have hpart : Finset.univ.filter (fun k : Fin t => k.val < s + 1) =
              insert ⟨s, by omega⟩ (Finset.univ.filter (fun k : Fin t => k.val < s)) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
          have hnot : (⟨s, by omega⟩ : Fin t) ∉ Finset.univ.filter (fun k : Fin t => k.val < s) := by simp
          rw [hpart, Finset.sum_insert hnot, ih (by omega)]
          have hg_s : g ⟨s, by omega⟩ = idxOf ⟨s + 1, hs⟩ - idxOf ⟨s, by omega⟩ := by
            simp only [g, hs, ↓reduceDIte]
          have hm1 : idxOf ⟨0, by omega⟩ ≤ idxOf ⟨s, by omega⟩ := hord_mono ⟨0, by omega⟩ ⟨s, by omega⟩ (Nat.zero_le _)
          have hm2 : idxOf ⟨s, by omega⟩ ≤ idxOf ⟨s + 1, hs⟩ := hord_mono ⟨s, by omega⟩ ⟨s + 1, hs⟩ (Nat.le_succ s)
          rw [hg_s]; omega
    have hpart_all : (Finset.univ : Finset (Fin t)) =
        insert ⟨t - 1, by omega⟩ (Finset.univ.filter (fun k : Fin t => k.val < t - 1)) := by
      ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff, true_iff]; omega
    have hnot_last : (⟨t - 1, by omega⟩ : Fin t) ∉ Finset.univ.filter (fun k : Fin t => k.val < t - 1) := by simp
    rw [hpart_all, Finset.sum_insert hnot_last, htele (t - 1) (by omega)]
    have hgl : g ⟨t - 1, by omega⟩ = (tourE.length - idxOf ⟨t - 1, by omega⟩) + idxOf ⟨0, by omega⟩ := by
      have hnl : ¬ ((t - 1) + 1 < t) := by omega
      simp only [g, hnl, ↓reduceDIte]
    have hm1 : idxOf ⟨0, by omega⟩ ≤ idxOf ⟨t - 1, by omega⟩ := hord_mono ⟨0, by omega⟩ ⟨t - 1, by omega⟩ (Nat.zero_le _)
    have hle_tot : idxOf ⟨t - 1, by omega⟩ ≤ tourE.length :=
      hfirst_lt _ ((hord_mem _).mp (List.get_mem _ _))
    rw [hgl]; omega
  obtain ⟨k0, hk0_gap⟩ := cyclic_gap_averaging t (2 * (U.card - 1)) ht_ge3 g (by omega)
  have hgap_le12 : g k0 + g ⟨(k0.val + 1) % t, Nat.mod_lt _ (by omega)⟩ ≤ 12 := by
    have h1 := eq_gaps_arithmetic U.card t 2 le_rfl ht_ge3 hU_le'
    have h2 : 2 * (2 * (U.card - 1)) = 4 * (U.card - 1) := by ring
    rw [h2] at hk0_gap; omega
  let ks : Fin 3 → Fin t := fun j => ⟨(k0.val + j.val) % t, Nat.mod_lt _ (by omega)⟩
  have hks_inj : Function.Injective ks := by
    intro a b hab
    have hval := congrArg Fin.val hab; dsimp only [ks] at hval
    apply Fin.ext; have ha := a.isLt; have hb := b.isLt; have hk := k0.isLt
    have h1 : (k0.val + a.val) % t = if k0.val + a.val < t then k0.val + a.val else k0.val + a.val - t :=
      mod_add_eq_ite hk (by omega)
    have h2 : (k0.val + b.val) % t = if k0.val + b.val < t then k0.val + b.val else k0.val + b.val - t :=
      mod_add_eq_ite hk (by omega)
    rw [h1, h2] at hval; split_ifs at hval <;> omega
  let e3 : Fin 3 → Fin m := fun j => ord.get ⟨(ks j).val, by omega⟩
  have he3_mem : ∀ j : Fin 3, e3 j ∈ attE := fun j => (hord_mem _).mp (List.get_mem _ _)
  have he3_inj : Function.Injective e3 := fun a b hab => by
    have hval := congrArg Fin.val (List.nodup_iff_injective_get.mp hord_nd hab)
    exact hks_inj (Fin.ext hval)
  let a3 : Fin 3 → Fin n := fun j => attU (e3 j)
  -- Helper: extract a walk of length `g k` in `tour` from `attU (ord[k])` to `attU (ord[(k+1)%t])`!
  have hwalk_gap : ∀ k : Fin t,
      ∃ (wv : List (Fin n)) (we : List (Fin m))
        (_hwe : we.length = g k) (_hwv : wv.length = we.length + 1),
        (∀ v ∈ wv, v ∈ U) ∧ (∀ f ∈ we, f ∈ T0.edges) ∧
        wv.get ⟨0, by omega⟩ = attU (ord.get ⟨k.val, by omega⟩) ∧
        wv.get ⟨we.length, by omega⟩ = attU (ord.get ⟨(k.val + 1) % t, by have := Nat.mod_lt (k.val + 1) (by omega : 0 < t); omega⟩) ∧
        (∀ i (hi : i < we.length), G.joins (we.get ⟨i, hi⟩) (wv.get ⟨i, by omega⟩) (wv.get ⟨i + 1, by omega⟩)) := by
    intro k
    have htour_in_U : ∀ v ∈ tourV, v ∈ U := by
      intro v hv
      obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hv
      by_cases h0 : tourE.length = 0
      · have hlen1 : tourV.length = 1 := by omega
        have hi0 : idx.val = 0 := by omega
        rw [← hidx, show idx = ⟨0, by omega⟩ from Fin.ext hi0, ht0]; exact T0.hx_mem
      · by_cases hlt : idx.val < tourE.length
        · have hj := htst idx.val hlt
          have hT := T0.hedges_sub (htT (tourE.get ⟨idx.val, hlt⟩) (List.get_mem tourE ⟨idx.val, hlt⟩))
          have ⟨huU, hvU⟩ := (Finset.mem_filter.mp hT).2
          rw [hidx] at hj
          rcases hj with ⟨hu, _⟩ | ⟨_, hv⟩ <;> [exact hu ▸ huU; exact hv ▸ hvU]
        · have hl : idx.val = tourE.length := by omega
          rw [← hidx, show idx = ⟨tourE.length, by omega⟩ from Fin.ext hl, htl]; exact T0.hx_mem
    by_cases hk : k.val + 1 < t
    · let p := idxOf k
      let q := idxOf ⟨k.val + 1, hk⟩
      have hpq : p ≤ q := hord_mono k ⟨k.val + 1, hk⟩ (Nat.le_succ k.val)
      have hq_le : q ≤ tourE.length := hfirst_lt _ ((hord_mem _).mp (List.get_mem _ _))
      let wv := (tourV.drop p).take (q - p + 1)
      let we := (tourE.drop p).take (q - p)
      have hwe_len : we.length = g k := by
        simp only [we, g, hk, ↓reduceDIte, List.length_take, List.length_drop, p, q]
        exact Nat.min_eq_left (by omega)
      have hwv_len : wv.length = we.length + 1 := by
        simp only [wv, hwe_len, g, hk, ↓reduceDIte, List.length_take, List.length_drop, p, q]
        rw [Nat.min_eq_left (by omega)]
      refine ⟨wv, we, hwe_len, hwv_len,
        fun v hv => htour_in_U v (List.mem_of_mem_drop (List.mem_of_mem_take hv)),
        fun f hf => htT f (List.mem_of_mem_drop (List.mem_of_mem_take hf)), ?_, ?_, ?_⟩
      · simp only [wv, list_get_take, list_get_drop, add_zero]
        exact hfirst_get _ ((hord_mem _).mp (List.get_mem _ _))
      · simp only [wv, list_get_take, list_get_drop, hwe_len, g, hk, ↓reduceDIte]
        have h1 : (⟨p + (q - p), by omega⟩ : Fin tourV.length) = ⟨q, by omega⟩ := Fin.ext (by dsimp only; omega)
        have h2 : (⟨(k.val + 1) % t, by have := Nat.mod_lt (k.val + 1) (by omega : 0 < t); omega⟩ : Fin ord.length) =
            ⟨k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
        rw [h1, h2]; exact hfirst_get _ ((hord_mem _).mp (List.get_mem _ _))
      · intro i hi
        have hi' : i < q - p := by simp [hwe_len, g, hk] at hi; exact hi
        have h1 : we.get ⟨i, hi⟩ = tourE.get ⟨p + i, by omega⟩ := by simp [we]
        have h2 : wv.get ⟨i, by omega⟩ = tourV.get ⟨p + i, by omega⟩ := by simp [wv]
        have h3 : wv.get ⟨i + 1, by omega⟩ = tourV.get ⟨p + i + 1, by omega⟩ := by
          simp only [wv, list_get_take, list_get_drop, add_assoc]
        rw [h1, h2, h3]; exact htst (p + i) (by omega)
    · let p := idxOf k
      let q := idxOf ⟨0, by omega⟩
      have hp_le : p ≤ tourE.length := hfirst_lt _ ((hord_mem _).mp (List.get_mem _ _))
      have hq_le : q ≤ tourE.length := hfirst_lt _ ((hord_mem _).mp (List.get_mem _ _))
      let wv := tourV.drop p ++ (tourV.drop 1).take q
      let we := tourE.drop p ++ tourE.take q
      have hwe_len : we.length = g k := by
        simp only [we, g, hk, ↓reduceDIte, List.length_append, List.length_drop, List.length_take, p, q]
        rw [Nat.min_eq_left hq_le]
      have hwv_len : wv.length = we.length + 1 := by
        simp only [wv, hwe_len, g, hk, ↓reduceDIte, List.length_append, List.length_drop, List.length_take, p, q]
        rw [Nat.min_eq_left (by omega : q ≤ tourV.length - 1)]; omega
      refine ⟨wv, we, hwe_len, hwv_len,
        fun v hv => by
          rcases List.mem_append.mp hv with h1 | h2
          · exact htour_in_U v (List.mem_of_mem_drop h1)
          · exact htour_in_U v (List.mem_of_mem_drop (List.mem_of_mem_take h2)),
        fun f hf => by
          rcases List.mem_append.mp hf with h1 | h2
          · exact htT f (List.mem_of_mem_drop h1)
          · exact htT f (List.mem_of_mem_take h2), ?_, ?_, ?_⟩
      · dsimp only [wv]; rw [list_get_append_left (by simp; omega)]; simp only [list_get_drop, add_zero]
        exact hfirst_get _ ((hord_mem _).mp (List.get_mem _ _))
      · have hmod0 : (k.val + 1) % t = 0 := by
          have hklt := k.isLt; have hkt : k.val + 1 = t := by omega
          rw [hkt]; exact Nat.mod_self t
        have hord0 : ord.get ⟨(k.val + 1) % t, by omega⟩ = ord.get ⟨0, by omega⟩ := by congr 1; exact Fin.ext hmod0
        rw [hord0]
        by_cases hq0 : q = 0
        · dsimp only [wv]
          rw [list_get_append_left (by simp only [hwe_len, g, hk, ↓reduceDIte, List.length_drop]; dsimp only [p, q] at *; omega)]
          simp only [list_get_drop, hwe_len, g, hk, ↓reduceDIte]
          have h1 : (⟨p + (tourE.length - p + q), by omega⟩ : Fin tourV.length) = ⟨tourE.length, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [h1, htl, ← ht0]
          have h2 : (⟨0, by omega⟩ : Fin tourV.length) = ⟨q, by omega⟩ := Fin.ext hq0.symm
          rw [h2]; exact hfirst_get _ ((hord_mem _).mp (List.get_mem _ _))
        · dsimp only [wv]; rw [list_get_append_right (by simp [hwe_len, g, hk]; omega)]
          simp only [List.length_drop, list_get_take, list_get_drop, hwe_len, g, hk, ↓reduceDIte]
          have h1 : (⟨1 + (tourE.length - p + q - (tourV.length - p)), by omega⟩ : Fin tourV.length) = ⟨q, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [h1]; exact hfirst_get _ ((hord_mem _).mp (List.get_mem _ _))
      · intro i hi
        by_cases h1 : i < tourE.length - p
        · have he_i : we.get ⟨i, hi⟩ = tourE.get ⟨p + i, by omega⟩ := by
            dsimp only [we]; rw [list_get_append_left (by simp; omega)]; simp
          have hv_i : wv.get ⟨i, by omega⟩ = tourV.get ⟨p + i, by omega⟩ := by
            dsimp only [wv]; rw [list_get_append_left (by simp; omega)]; simp
          have hv_i1 : wv.get ⟨i + 1, by omega⟩ = tourV.get ⟨p + i + 1, by omega⟩ := by
            dsimp only [wv]; rw [list_get_append_left (by simp; omega)]
            simp only [list_get_drop, add_assoc]
          rw [he_i, hv_i, hv_i1]; exact htst (p + i) (by omega)
        · let s := i - (tourE.length - p)
          have hs_lt : s < q := by simp [hwe_len, g, hk] at hi; omega
          have he_i : we.get ⟨i, hi⟩ = tourE.get ⟨s, by omega⟩ := by
            dsimp only [we]; rw [list_get_append_right (by simp; omega)]; simp [s]
          have hv_i : wv.get ⟨i, by omega⟩ = tourV.get ⟨s, by omega⟩ := by
            by_cases hs0 : s = 0
            · dsimp only [wv]; rw [list_get_append_left (by simp; omega)]
              simp only [list_get_drop]
              have h1' : (⟨p + i, by omega⟩ : Fin tourV.length) = ⟨tourE.length, by omega⟩ := Fin.ext (by dsimp only; omega)
              have h2' : (⟨s, by omega⟩ : Fin tourV.length) = ⟨0, by omega⟩ := Fin.ext hs0
              rw [h1', h2', htl, ht0]
            · dsimp only [wv]; rw [list_get_append_right (by simp; omega)]
              simp only [List.length_drop, list_get_take, list_get_drop]
              congr 1; exact Fin.ext (by dsimp only [s]; omega)
          have hv_i1 : wv.get ⟨i + 1, by omega⟩ = tourV.get ⟨s + 1, by omega⟩ := by
            dsimp only [wv]; rw [list_get_append_right (by simp; omega)]
            simp only [List.length_drop, list_get_take, list_get_drop]
            congr 1; exact Fin.ext (by dsimp only [s]; omega)
          rw [he_i, hv_i, hv_i1]; exact htst s (by omega)
  obtain ⟨wv01, we01, hl01, hvl01, hU01, hT01, h01s, h01e, hst01⟩ := hwalk_gap k0
  obtain ⟨wv12, we12, hl12, hvl12, hU12, hT12, h12s, h12e, hst12⟩ := hwalk_gap ⟨(k0.val + 1) % t, Nat.mod_lt _ (by omega)⟩
  have hrev_walk : ∀ (wv : List (Fin n)) (we : List (Fin m))
      (_hlen : wv.length = we.length + 1), (∀ v ∈ wv, v ∈ U) → (∀ f ∈ we, f ∈ T0.edges) →
      (∀ i (hi : i < we.length), G.joins (we.get ⟨i, hi⟩) (wv.get ⟨i, by omega⟩) (wv.get ⟨i + 1, by omega⟩)) →
      ∃ (wv' : List (Fin n)) (we' : List (Fin m))
        (_hwe' : we'.length = we.length) (_hwv' : wv'.length = we'.length + 1),
        (∀ v ∈ wv', v ∈ U) ∧ (∀ f ∈ we', f ∈ T0.edges) ∧
        wv'.get ⟨0, by omega⟩ = wv.get ⟨we.length, by omega⟩ ∧
        wv'.get ⟨we'.length, by omega⟩ = wv.get ⟨0, by omega⟩ ∧
        (∀ i (hi : i < we'.length), G.joins (we'.get ⟨i, hi⟩) (wv'.get ⟨i, by omega⟩) (wv'.get ⟨i + 1, by omega⟩)) := by
    intro wv we hlen hU hT hst
    refine ⟨wv.reverse, we.reverse, by simp, by simp; omega,
      fun v hv => hU v (List.mem_reverse.mp hv), fun f hf => hT f (List.mem_reverse.mp hf),
      by simp only [list_get_reverse]; congr 1; exact Fin.ext (by dsimp only; omega),
      by simp only [list_get_reverse, List.length_reverse]; congr 1; exact Fin.ext (by dsimp only; omega), ?_⟩
    intro i hi
    simp only [List.length_reverse] at hi
    have h1 : we.reverse.get ⟨i, by simp; omega⟩ = we.get ⟨we.length - 1 - i, by omega⟩ :=
      list_get_reverse we ⟨i, by simp; omega⟩
    have h2 : wv.reverse.get ⟨i, by simp; omega⟩ = wv.get ⟨we.length - i, by omega⟩ := by
      simp only [list_get_reverse]; congr 1; exact Fin.ext (by dsimp only; omega)
    have h3 : wv.reverse.get ⟨i + 1, by simp; omega⟩ = wv.get ⟨we.length - 1 - i, by omega⟩ := by
      simp only [list_get_reverse]; congr 1; exact Fin.ext (by dsimp only; omega)
    rw [h1, h2, h3]
    have hj := hst (we.length - 1 - i) (by omega)
    have hidx : (⟨we.length - 1 - i + 1, by omega⟩ : Fin wv.length) = ⟨we.length - i, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hidx] at hj; exact joins_symm.mp hj
  have hmid_eq : wv01.get ⟨we01.length, by omega⟩ = wv12.get ⟨0, by omega⟩ := by
    rw [h01e, h12s]
  let wv02 := wv01 ++ wv12.drop 1
  let we02 := we01 ++ we12
  have hl02 : we02.length = g k0 + g ⟨(k0.val + 1) % t, Nat.mod_lt _ (by omega)⟩ := by simp [we02, hl01, hl12]
  have hvl02 : wv02.length = we02.length + 1 := by simp [wv02, we02, hvl01, hvl12]; omega
  have hst02 : ∀ i (hi : i < we02.length),
      G.joins (we02.get ⟨i, hi⟩) (wv02.get ⟨i, by omega⟩) (wv02.get ⟨i + 1, by omega⟩) := by
    intro i hi
    by_cases h1 : i < we01.length
    · have he_i : we02.get ⟨i, hi⟩ = we01.get ⟨i, h1⟩ := by dsimp only [we02]; rw [list_get_append_left h1]
      have hv_i : wv02.get ⟨i, by omega⟩ = wv01.get ⟨i, by omega⟩ := by dsimp only [wv02]; rw [list_get_append_left (by omega)]
      have hv_i1 : wv02.get ⟨i + 1, by omega⟩ = wv01.get ⟨i + 1, by omega⟩ := by dsimp only [wv02]; rw [list_get_append_left (by omega)]
      rw [he_i, hv_i, hv_i1]; exact hst01 i h1
    · let s := i - we01.length
      have hs_lt : s < we12.length := by simp [we02] at hi; omega
      have he_i : we02.get ⟨i, hi⟩ = we12.get ⟨s, hs_lt⟩ := by dsimp only [we02]; rw [list_get_append_right (by omega)]
      have hv_i : wv02.get ⟨i, by omega⟩ = wv12.get ⟨s, by omega⟩ := by
        by_cases hs0 : s = 0
        · dsimp only [wv02]; rw [list_get_append_left (by omega)]
          have h1' : (⟨i, by omega⟩ : Fin wv01.length) = ⟨we01.length, by omega⟩ := Fin.ext (by dsimp only; omega)
          have h2' : (⟨s, by omega⟩ : Fin wv12.length) = ⟨0, by omega⟩ := Fin.ext hs0
          rw [h1', h2', hmid_eq]
        · dsimp only [wv02]; rw [list_get_append_right (by omega)]
          simp only [list_get_drop]; congr 1; exact Fin.ext (by dsimp only [s]; omega)
      have hv_i1 : wv02.get ⟨i + 1, by omega⟩ = wv12.get ⟨s + 1, by omega⟩ := by
        dsimp only [wv02]; rw [list_get_append_right (by omega)]
        simp only [list_get_drop]; congr 1; exact Fin.ext (by dsimp only [s]; omega)
      rw [he_i, hv_i, hv_i1]; exact hst12 s hs_lt
  have hk_add2 : ((k0.val + 1) % t + 1) % t = (k0.val + 2) % t := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
  have h02s : wv02.get ⟨0, by omega⟩ = a3 0 := by
    dsimp only [wv02]; rw [list_get_append_left (by omega)]
    rw [h01s]; dsimp only [a3, e3, ks]; congr 2; exact Fin.ext (by simp [Nat.mod_eq_of_lt k0.isLt])
  have h02e : wv02.get ⟨we02.length, by omega⟩ = a3 2 := by
    by_cases h12z : we12.length = 0
    · dsimp only [wv02]; rw [list_get_append_left (by simp [we02, h12z]; omega)]
      have h1' : (⟨we02.length, by omega⟩ : Fin wv01.length) = ⟨we01.length, by omega⟩ := Fin.ext (by simp [we02, h12z])
      rw [h1', hmid_eq]
      have h2' : (⟨0, by omega⟩ : Fin wv12.length) = ⟨we12.length, by omega⟩ := Fin.ext h12z.symm
      rw [h2', h12e]; dsimp only [a3, e3, ks]; congr 2; exact Fin.ext (by dsimp only; exact hk_add2)
    · dsimp only [wv02]; rw [list_get_append_right (by simp [we02]; omega)]
      simp only [list_get_drop]
      have h1' : (⟨1 + (we02.length - wv01.length), by omega⟩ : Fin wv12.length) = ⟨we12.length, by omega⟩ :=
        Fin.ext (by dsimp only; simp [we02]; omega)
      rw [h1', h12e]; dsimp only [a3, e3, ks]; congr 2; exact Fin.ext (by dsimp only; exact hk_add2)
  have hpos3_ex : ∀ j : Fin 3, ∃ idx : Fin vs.length, vs.get idx = attC (e3 j) := fun j =>
    List.mem_iff_get.mp (List.mem_toFinset.mp (hatt_spec (e3 j) (he3_mem j)).2.1)
  let pos3 : Fin 3 → Fin vs.length := fun j => (hpos3_ex j).choose
  have hpos3_eq : ∀ j : Fin 3, vs.get (pos3 j) = attC (e3 j) := fun j => (hpos3_ex j).choose_spec
  have hpos3_inj : Function.Injective pos3 := fun p q hpq => by
    have heqC : attC (e3 p) = attC (e3 q) := (hpos3_eq p).symm.trans ((congrArg vs.get hpq).trans (hpos3_eq q))
    have hjo_p := (hatt_spec (e3 p) (he3_mem p)).2.2
    have hjo_q := (hatt_spec (e3 q) (he3_mem q)).2.2
    have he_eq := (attachment_ends_distinct hcubic hcyc.1 U hdisj).1 (e3 p) (he3_mem p) (e3 q) (he3_mem q)
      (attC (e3 p)) (hatt_spec (e3 p) (he3_mem p)).2.1
      (joins_iff_inc_other.mp hjo_p).1 (heqC ▸ (joins_iff_inc_other.mp hjo_q).1)
    exact he3_inj he_eq
  refine three_close_attachments_impossible hcyc hvsW hUW hdisj hshort 12 (by omega)
    a3 e3 pos3 (fun j => T0.dist (a3 j)) hpos3_inj he3_inj
    (fun j => by rw [hpos3_eq j]; exact (hatt_spec (e3 j) (he3_mem j)).2.2) ?_
  have ha0 : wv01.get ⟨0, by omega⟩ = a3 0 := by
    rw [h01s]; dsimp only [a3, e3, ks]; congr 2; exact Fin.ext (by simp [Nat.mod_eq_of_lt k0.isLt])
  have ha1 : wv01.get ⟨we01.length, by omega⟩ = a3 1 := by
    rw [h01e]; rfl
  have ha1' : wv12.get ⟨0, by omega⟩ = a3 1 := by rw [← hmid_eq, ha1]
  have ha2 : wv12.get ⟨we12.length, by omega⟩ = a3 2 := by
    rw [h12e]; dsimp only [a3, e3, ks]; congr 2; exact Fin.ext (by dsimp only; exact hk_add2)
  have hmk : ∀ (wv : List (Fin n)) (we : List (Fin m)) (p q : Fin 3),
      we.length ≤ 12 → (_hvl : wv.length = we.length + 1) → (∀ v ∈ wv, v ∈ U) → (∀ f ∈ we, f ∈ T0.edges) →
      wv.get ⟨0, by omega⟩ = a3 p → wv.get ⟨we.length, by omega⟩ = a3 q →
      (∀ i (hi : i < we.length), G.joins (we.get ⟨i, hi⟩) (wv.get ⟨i, by omega⟩) (wv.get ⟨i + 1, by omega⟩)) →
      ∃ (pv : List (Fin n)) (pe : List (Fin m)) (_hpl : pv.length = pe.length + 1),
        pv.Nodup ∧ pe.Nodup ∧ (∀ v ∈ pv, v ∈ U) ∧
        pv.get ⟨0, by omega⟩ = a3 p ∧ pv.get ⟨pe.length, by omega⟩ = a3 q ∧
        (∀ i (hi : i < pe.length), G.joins (pe.get ⟨i, hi⟩) (pv.get ⟨i, by omega⟩) (pv.get ⟨i + 1, by omega⟩)) ∧
        pe.length ≤ 12 ∧ Even (pe.length + T0.dist (a3 p) + T0.dist (a3 q)) := by
    intro wv we p q hle hvl hU hT hs he hst
    obtain ⟨pv, pe, hpl, hpnd, hpend, hpU, hp0, hplst, _, hpst, hple, hppar⟩ :=
      bfsTree_walk_to_simple_path T0 we.length wv we le_rfl hvl hU hT hst
    rw [hs] at hp0 hppar; rw [he] at hplst hppar
    exact ⟨pv, pe, hpl, hpnd, hpend, hpU, hp0, hplst, hpst, by omega, hppar⟩
  intro p q hpq
  match p, q with
  | ⟨0, _⟩, ⟨1, _⟩ => exact hmk wv01 we01 0 1 (by omega) hvl01 hU01 hT01 ha0 ha1 hst01
  | ⟨1, _⟩, ⟨2, _⟩ => exact hmk wv12 we12 1 2 (by omega) hvl12 hU12 hT12 ha1' ha2 hst12
  | ⟨0, _⟩, ⟨2, _⟩ =>
      exact hmk wv02 we02 0 2 (by omega) hvl02
        (fun v hv => by rcases List.mem_append.mp hv with h1 | h2; exact hU01 v h1; exact hU12 v (List.mem_of_mem_drop h2))
        (fun f hf => by rcases List.mem_append.mp hf with h1 | h2; exact hT01 f h1; exact hT12 f h2)
        h02s h02e hst02
  | ⟨1, _⟩, ⟨0, _⟩ =>
      obtain ⟨rv, re, hrl, hrvl, hrU, hrT, hrs, hre, hrst⟩ := hrev_walk wv01 we01 hvl01 hU01 hT01 hst01
      exact hmk rv re 1 0 (by omega) hrvl hrU hrT (hrs.trans ha1) (hre.trans ha0) hrst
  | ⟨2, _⟩, ⟨1, _⟩ =>
      obtain ⟨rv, re, hrl, hrvl, hrU, hrT, hrs, hre, hrst⟩ := hrev_walk wv12 we12 hvl12 hU12 hT12 hst12
      exact hmk rv re 2 1 (by omega) hrvl hrU hrT (hrs.trans ha2) (hre.trans ha1') hrst
  | ⟨2, _⟩, ⟨0, _⟩ =>
      obtain ⟨rv, re, hrl, hrvl, hrU, hrT, hrs, hre, hrst⟩ := hrev_walk wv02 we02 hvl02
        (fun v hv => by rcases List.mem_append.mp hv with h1 | h2; exact hU01 v h1; exact hU12 v (List.mem_of_mem_drop h2))
        (fun f hf => by rcases List.mem_append.mp hf with h1 | h2; exact hT01 f h1; exact hT12 f h2)
        hst02
      exact hmk rv re 2 0 (by omega) hrvl hrU hrT (hrs.trans h02e) (hre.trans h02s) hrst
  | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hpq
  | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hpq
  | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl hpq

end EulerTourGaps

/-! ### 3. Chords & Two-Edge Ears (Section 2.3, lines 618–638) -/

section ChordsAndEars

variable {n m : ℕ}

/-- A short external path on a cycle `C = (vs, es)` inside `G[W]`:
EITHER a **chord** (`extVert = none`, 1 edge `e ∉ es` joining `vs[ia]` and `vs[ib]`),
OR a **2-edge ear** (`extVert = some u` with `u ∈ W \ V(C)`, 2 distinct edges `e₁, e₂`
joining `vs[ia] - u - vs[ib]`). -/
structure ShortExtPath (G : Multigraph n m) (W : Finset (Fin n))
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

/-- Parity & arc-length theorem for chords and 2-edge ears (lines 619–625):
For a shortest simple even cycle `C` of length `ℓ ≥ 8` in a simple triangle-free `G[W]`:
- Every chord (`edges.length = 1`) joins positions of the SAME parity (`(ia + ib) % 2 = 0`),
  and every 2-edge ear (`edges.length = 2`) joins positions of OPPOSITE parity (`(ia + ib) % 2 = 1`)!
  Equivalently: **`(P.edges.length + P.ia.val + P.ib.val) % 2 = 1`**!
- Both arcs between `ia` and `ib` have length STRICTLY greater than `P.edges.length`! -/
theorem shortExtPath_parity_and_arcs {G : Multigraph n m} {W : Finset (Fin n)}
    {vs : List (Fin n)} {es : List (Fin m)}
    (hcyc : G.IsSimpleEvenCycle vs es) (hL8 : 8 ≤ es.length)
    (hvsW : ∀ v ∈ vs, v ∈ W) (hsimp : IsSimpleTriangleFreeOn G W)
    (hshort : HasNoShortEvenCycleOn G W (es.length - 1))
    (P : ShortExtPath G W vs es) :
    Odd (P.edges.length + P.ia.val + P.ib.val) ∧
    P.edges.length < (P.ib.val + es.length - P.ia.val) % es.length ∧
    P.edges.length < (P.ia.val + es.length - P.ib.val) % es.length := by
  let L := es.length
  have hvl : vs.length = L := hcyc.1.2.1.symm
  have hL_even : Even L := by rw [← hvl]; exact hcyc.2.2
  have hL_pos : 0 < L := by omega
  have hmod_lt : ∀ m, m % L < vs.length := fun m => hvl.symm ▸ Nat.mod_lt m hL_pos
  let d1 := (P.ib.val + L - P.ia.val) % L
  let d2 := (P.ia.val + L - P.ib.val) % L
  have hd1_ite : d1 = if P.ia.val ≤ P.ib.val then P.ib.val - P.ia.val else P.ib.val + L - P.ia.val :=
    mod_sub_eq_ite (hvl ▸ P.ia.isLt) (hvl ▸ P.ib.isLt)
  have hd2_ite : d2 = if P.ib.val ≤ P.ia.val then P.ia.val - P.ib.val else P.ia.val + L - P.ib.val :=
    mod_sub_eq_ite (hvl ▸ P.ib.isLt) (hvl ▸ P.ia.isLt)
  have hd_sum : d1 + d2 = L := by
    have h1 : P.ia.val < L := hvl ▸ P.ia.isLt
    have h2 : P.ib.val < L := hvl ▸ P.ib.isLt
    have hne := Fin.val_ne_of_ne P.hne
    rw [hd1_ite, hd2_ite]; split_ifs <;> omega
  -- Part 1: `(P.edges.length + ia + ib)` MUST be ODD (else shorter arc closes a shorter even cycle)!
  have hodd : Odd (P.edges.length + P.ia.val + P.ib.val) := by
    by_contra hnot
    have hev : Even (P.edges.length + P.ia.val + P.ib.val) := Nat.not_odd_iff_even.mp hnot
    cases hopt : P.extVert with
    | none =>
        have hs := P.hspec; rw [hopt] at hs
        obtain ⟨e, hed, he_not, hjo⟩ := hs
        have hglue_chord : ∀ (iS iE : Fin vs.length), G.joins e (vs.get iS) (vs.get iE) →
            let d := (iE.val + L - iS.val) % L
            1 ≤ d → d ≤ L / 2 → Even (1 + iS.val + iE.val) → False := by
          intro iS iE hjoSE d hd1 hd_half hevSE
          have hiS : iS.val < L := hvl ▸ iS.isLt
          have hiE : iE.val < L := hvl ▸ iE.isLt
          have hd_ite : d = if iS.val ≤ iE.val then iE.val - iS.val else iE.val + L - iS.val :=
            mod_sub_eq_ite hiS hiE
          have hd_ge2 : 2 ≤ d := by
            by_contra hlt2
            have hd_eq1 : d = 1 := by omega
            have hnext : (iS.val + 1) % L = iE.val := by
              rw [mod_add_eq_ite hiS (by omega : 1 < L)]
              rw [hd_ite] at hd_eq1; split_ifs at hd_eq1 ⊢ <;> omega
            have hj_cyc := hcyc.1.2.2.2.2 iS.val iS.isLt (by omega)
            have hget_next : vs.get ⟨(iS.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩ = vs.get iE := by
              congr 1; apply Fin.ext; change (iS.val + 1) % vs.length = iE.val
              rw [show (iS.val + 1) % vs.length = (iS.val + 1) % L from congrArg (_ % ·) hvl]; exact hnext
            rw [hget_next] at hj_cyc
            have he_inW : e ∈ G.internalEdges W := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have h1 := hvsW _ (List.get_mem vs iS); have h2 := hvsW _ (List.get_mem vs iE)
              rcases hjoSE with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> [exact ⟨hu.symm ▸ h1, hv.symm ▸ h2⟩; exact ⟨hu.symm ▸ h2, hv.symm ▸ h1⟩]
            have hf_inW : es.get ⟨iS.val, by omega⟩ ∈ G.internalEdges W := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have h1 := hvsW _ (List.get_mem vs iS); have h2 := hvsW _ (List.get_mem vs iE)
              rcases hj_cyc with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> [exact ⟨hu.symm ▸ h1, hv.symm ▸ h2⟩; exact ⟨hu.symm ▸ h2, hv.symm ▸ h1⟩]
            have hsame : e = es.get ⟨iS.val, by omega⟩ := by
              refine hsimp.1 e he_inW _ hf_inW ?_
              rcases hjoSE with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases hj_cyc with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
              · exact Or.inl ⟨hu1.trans hu2.symm, hv1.trans hv2.symm⟩
              · exact Or.inr ⟨hu1.trans hv2.symm, hv1.trans hu2.symm⟩
              · exact Or.inr ⟨hu1.trans hv2.symm, hv1.trans hu2.symm⟩
              · exact Or.inl ⟨hu1.trans hu2.symm, hv1.trans hv2.symm⟩
            exact he_not (hsame ▸ List.get_mem _ _)
          let arcV := (List.range (d + 1)).map fun k => vs.get ⟨(iS.val + k) % L, hmod_lt _⟩
          let arcE := (List.range d).map fun k => es.get ⟨(iS.val + k) % L, Nat.mod_lt _ hL_pos⟩
          have harcV_nd : arcV.Nodup := by
            rw [List.nodup_map_iff_inj_on List.nodup_range]
            intro a ha b hb heq; rw [List.mem_range] at ha hb
            have hinj := congrArg Fin.val (List.nodup_iff_injective_get.mp hcyc.1.2.2.1 heq)
            dsimp only at hinj
            rw [mod_add_eq_ite hiS (by omega), mod_add_eq_ite hiS (by omega)] at hinj
            split_ifs at hinj <;> omega
          have harcE_nd : arcE.Nodup := by
            rw [List.nodup_map_iff_inj_on List.nodup_range]
            intro a ha b hb heq; rw [List.mem_range] at ha hb
            have hinj := congrArg Fin.val (List.nodup_iff_injective_get.mp hcyc.1.2.2.2.1 heq)
            dsimp only at hinj
            rw [mod_add_eq_ite hiS (by omega), mod_add_eq_ite hiS (by omega)] at hinj
            split_ifs at hinj <;> omega
          have hcyc_ch : G.IsSimpleCycle arcV (arcE ++ [e]) := by
            refine simple_cycle_of_path_plus_edge arcV arcE e (by simp [arcV, arcE]) (by simp [arcE]; omega)
              harcV_nd harcE_nd (fun hm => by rcases List.mem_map.mp hm with ⟨k, _, hke⟩; exact he_not (hke ▸ List.get_mem _ _))
              ?_ ?_
            · intro k hk
              simp only [arcE, List.length_map, List.length_range] at hk
              simp only [arcE, arcV, list_get_map, list_get_range]
              have hnext : (⟨(iS.val + (k + 1)) % L, hmod_lt _⟩ : Fin vs.length) =
                  ⟨((iS.val + k) % L + 1) % vs.length, Nat.mod_lt _ (by omega)⟩ := by
                apply Fin.ext; change (iS.val + (k + 1)) % L = ((iS.val + k) % L + 1) % vs.length
                rw [show ((iS.val + k) % L + 1) % vs.length = ((iS.val + k) % L + 1) % L from congrArg (_ % ·) hvl,
                    ← add_assoc]
                symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              rw [hnext]; exact hcyc.1.2.2.2.2 ((iS.val + k) % L) (hmod_lt _) (Nat.mod_lt _ hL_pos)
            · simp only [arcE, arcV, List.length_map, List.length_range, list_get_map, list_get_range, add_zero]
              have h1 : (⟨(iS.val + d) % L, hmod_lt _⟩ : Fin vs.length) = iE := by
                apply Fin.ext; dsimp only
                rw [mod_add_eq_ite hiS (by omega), hd_ite]; split_ifs <;> omega
              have h2 : (⟨iS.val % L, hmod_lt _⟩ : Fin vs.length) = iS :=
                Fin.ext (by dsimp only; exact Nat.mod_eq_of_lt hiS)
              rw [h1, h2]; exact joins_symm.mp hjoSE
          have heven_ch : Even arcV.length := by
            simp only [arcV, List.length_map, List.length_range]
            rcases hL_even with ⟨half, hhalf⟩; rcases hevSE with ⟨p, hp⟩
            by_cases h : iS.val ≤ iE.val
            · have : d = iE.val - iS.val := by rw [hd_ite]; simp only [h, ↓reduceIte]
              exact ⟨p - iS.val, by omega⟩
            · have : d = iE.val + L - iS.val := by rw [hd_ite]; simp only [h, ↓reduceIte]
              exact ⟨p + half - iS.val, by omega⟩
          have hge4_ch : 4 ≤ arcV.length := by
            rcases heven_ch with ⟨k, hk⟩
            have hge3 : 3 ≤ arcV.length := by simp [arcV]; omega
            omega
          have hgt := hshort arcV (arcE ++ [e])
            (fun v hv => by rcases List.mem_map.mp hv with ⟨k, _, rfl⟩; exact hvsW _ (List.get_mem _ _))
            ⟨hcyc_ch, hge4_ch, heven_ch⟩
          simp only [List.length_append, List.length_singleton, arcE, List.length_map, List.length_range] at hgt
          omega
        rw [hed, List.length_singleton] at hev
        have h1 : P.ia.val < L := hvl ▸ P.ia.isLt
        have h2 : P.ib.val < L := hvl ▸ P.ib.isLt
        have hne := Fin.val_ne_of_ne P.hne
        have hd1_pos : 1 ≤ d1 := by rw [hd1_ite]; split_ifs <;> omega
        have hd2_pos : 1 ≤ d2 := by rw [hd2_ite]; split_ifs <;> omega
        by_cases hdir : d1 ≤ L / 2
        · exact hglue_chord P.ia P.ib hjo hd1_pos hdir hev
        · have hd2_le : d2 ≤ L / 2 := by rcases hL_even with ⟨half, hhalf⟩; omega
          exact hglue_chord P.ib P.ia (joins_symm.mp hjo) hd2_pos hd2_le (by rcases hev with ⟨k, hk⟩; exact ⟨k, by omega⟩)
    | some u =>
        have hs := P.hspec; rw [hopt] at hs
        obtain ⟨e₁, e₂, hed, hene, huW, hu_notC, hjo1, hjo2⟩ := hs
        rw [hed, List.length_cons, List.length_singleton] at hev
        have hpar0 : Even (0 + P.ia.val + P.ib.val) := by rcases hev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
        obtain ⟨vs', es', hcyc', hsub', hlen'⟩ :=
          glue_path_with_shorter_cycle_arc hcyc [u] [] rfl (List.nodup_singleton u) List.nodup_nil
            (fun v hv => by rw [List.mem_singleton.mp hv]; exact hu_notC)
            (fun i hi => by simp at hi) P.ia P.ib P.hne e₁ e₂ hene hjo1 hjo2 hpar0
        have hgt := hshort vs' es' (fun v hv => by
          rcases hsub' v hv with h1 | h2
          · exact hvsW v h1
          · rw [List.mem_singleton.mp h2]; exact huW) hcyc'
        simp only [List.length_nil, zero_add] at hlen'
        omega
  -- Part 2: Both arcs are strictly longer than `P.edges.length` (by parity + simplicity + triangle-freeness)!
  have harcs_gt : P.edges.length < d1 ∧ P.edges.length < d2 := by
    cases hopt : P.extVert with
    | none =>
        have hs := P.hspec; rw [hopt] at hs
        obtain ⟨e, hed, _, _⟩ := hs
        rw [hed, List.length_singleton] at hodd ⊢
        rcases hL_even with ⟨half, hhalf⟩
        rcases hodd with ⟨k, hk⟩
        have h1 : P.ia.val < L := hvl ▸ P.ia.isLt
        have h2 : P.ib.val < L := hvl ▸ P.ib.isLt
        have hne := Fin.val_ne_of_ne P.hne
        rw [hd1_ite, hd2_ite]; split_ifs <;> omega
    | some u =>
        have hs := P.hspec; rw [hopt] at hs
        obtain ⟨e₁, e₂, hed, _, huW, hu_notC, hjo1, hjo2⟩ := hs
        rw [hed, List.length_cons, List.length_singleton] at hodd ⊢
        have hne1 : ∀ (iS iE : Fin vs.length), G.joins e₁ (vs.get iS) u ∨ G.joins e₁ u (vs.get iS) →
            G.joins e₂ (vs.get iE) u ∨ G.joins e₂ u (vs.get iE) →
            (iE.val + L - iS.val) % L ≠ 1 := by
          intro iS iE hj1 hj2 hd1eq
          have hiS : iS.val < L := hvl ▸ iS.isLt
          have hiE : iE.val < L := hvl ▸ iE.isLt
          have hnext : (iS.val + 1) % L = iE.val := by
            rw [mod_add_eq_ite hiS (by omega : 1 < L)]
            rw [mod_sub_eq_ite hiS hiE] at hd1eq; split_ifs at hd1eq ⊢ <;> omega
          have hj_cyc := hcyc.1.2.2.2.2 iS.val iS.isLt (by omega)
          have hget_next : vs.get ⟨(iS.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩ = vs.get iE := by
            congr 1; apply Fin.ext; change (iS.val + 1) % vs.length = iE.val
            rw [show (iS.val + 1) % vs.length = (iS.val + 1) % L from congrArg (_ % ·) hvl]; exact hnext
          rw [hget_next] at hj_cyc
          have ha_ne_b : vs.get iS ≠ vs.get iE := fun h => by
            have := congrArg Fin.val (List.nodup_iff_injective_get.mp hcyc.1.2.2.1 h)
            rw [mod_sub_eq_ite hiS hiE] at hd1eq; split_ifs at hd1eq <;> omega
          have ha_ne_u : vs.get iS ≠ u := fun h => hu_notC (h ▸ List.get_mem _ _)
          have hb_ne_u : vs.get iE ≠ u := fun h => hu_notC (h ▸ List.get_mem _ _)
          have hj1' : G.joins e₁ (vs.get iS) u := by rcases hj1 with h | h; exact h; exact joins_symm.mp h
          have hj2' : G.joins e₂ u (vs.get iE) := by rcases hj2 with h | h; exact joins_symm.mp h; exact h
          have hinW : ∀ f a b, a ∈ W → b ∈ W → G.joins f a b → f ∈ G.internalEdges W := fun f a b ha hb hj =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact ⟨h1.symm ▸ ha, h2.symm ▸ hb⟩; exact ⟨h1.symm ▸ hb, h2.symm ▸ ha⟩]⟩
          exact hsimp.2 e₁ (hinW e₁ _ _ (hvsW _ (List.get_mem _ _)) huW hj1')
            e₂ (hinW e₂ _ _ huW (hvsW _ (List.get_mem _ _)) hj2')
            (es.get ⟨iS.val, by omega⟩) (hinW _ _ _ (hvsW _ (List.get_mem _ _)) (hvsW _ (List.get_mem _ _)) hj_cyc)
            (vs.get iS) u (vs.get iE) ha_ne_u hb_ne_u.symm ha_ne_b hj1' hj2' (joins_symm.mp hj_cyc)
        have h1_ne : d1 ≠ 1 := hne1 P.ia P.ib (Or.inl hjo1) (Or.inr hjo2)
        have h2_ne : d2 ≠ 1 := by
          intro hd2eq
          have h1 : P.ia.val < L := hvl ▸ P.ia.isLt
          have h2 : P.ib.val < L := hvl ▸ P.ib.isLt
          have hnext : (P.ib.val + 1) % L = P.ia.val := by
            rw [mod_add_eq_ite h2 (by omega : 1 < L)]
            rw [hd2_ite] at hd2eq; split_ifs at hd2eq ⊢ <;> omega
          have hj_cyc := hcyc.1.2.2.2.2 P.ib.val P.ib.isLt (by omega)
          have hget_next : vs.get ⟨(P.ib.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩ = vs.get P.ia := by
            congr 1; apply Fin.ext; change (P.ib.val + 1) % vs.length = P.ia.val
            rw [show (P.ib.val + 1) % vs.length = (P.ib.val + 1) % L from congrArg (_ % ·) hvl]; exact hnext
          rw [hget_next] at hj_cyc
          have ha_ne_b : vs.get P.ib ≠ vs.get P.ia := fun h => P.hne (List.nodup_iff_injective_get.mp hcyc.1.2.2.1 h).symm
          have ha_ne_u : vs.get P.ib ≠ u := fun h => hu_notC (h ▸ List.get_mem _ _)
          have hb_ne_u : vs.get P.ia ≠ u := fun h => hu_notC (h ▸ List.get_mem _ _)
          have hinW : ∀ f a b, a ∈ W → b ∈ W → G.joins f a b → f ∈ G.internalEdges W := fun f a b ha hb hj =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact ⟨h1.symm ▸ ha, h2.symm ▸ hb⟩; exact ⟨h1.symm ▸ hb, h2.symm ▸ ha⟩]⟩
          exact hsimp.2 e₂ (hinW e₂ _ _ huW (hvsW _ (List.get_mem _ _)) hjo2)
            e₁ (hinW e₁ _ _ (hvsW _ (List.get_mem _ _)) huW hjo1)
            (es.get ⟨P.ib.val, by omega⟩) (hinW _ _ _ (hvsW _ (List.get_mem _ _)) (hvsW _ (List.get_mem _ _)) hj_cyc)
            (vs.get P.ib) u (vs.get P.ia) ha_ne_u hb_ne_u.symm ha_ne_b (joins_symm.mp hjo2) (joins_symm.mp hjo1) (joins_symm.mp hj_cyc)
        rcases hL_even with ⟨half, hhalf⟩
        rcases hodd with ⟨k, hk⟩
        have h1 : P.ia.val < L := hvl ▸ P.ia.isLt
        have h2 : P.ib.val < L := hvl ▸ P.ib.isLt
        have hne := Fin.val_ne_of_ne P.hne
        rw [hd1_ite] at h1_ne; rw [hd2_ite] at h2_ne
        rw [hd1_ite, hd2_ite]; split_ifs at h1_ne h2_ne ⊢ <;> omega
  exact ⟨hodd, harcs_gt.1, harcs_gt.2⟩

/-- Standalone 2-arc + 2-`ShortExtPath` cycle contradiction helper for `at_most_one_shortExtPath`:
glues Arc 1 (`s1 → t1`, forward, len `o_t1 ≥ 1`) + `Q1` + Arc 2 (`s2 → t2` forward if `rev2 = false`,
or `t2 → s2` reversed if `rev2 = true`, len `o_t2 - o_s2 ≥ 1`) + `Q2` into a simple even cycle in `G[W]`
strictly shorter than `C = (vs, es)`, contradicting `hshort`. -/
private lemma two_arc_short_cycle_contradiction {G : Multigraph n m}
    {W : Finset (Fin n)} {vs : List (Fin n)} {es : List (Fin m)}
    (hcyc : G.IsSimpleEvenCycle vs es)
    (hvsW : ∀ v ∈ vs, v ∈ W)
    (hshort : HasNoShortEvenCycleOn G W (es.length - 1))
    (rev2 : Bool)
    (s1 t1 s2 t2 : Fin vs.length)
    (Q1 Q2 : ShortExtPath G W vs es)
    (h1 : 1 ≤ (t1.val + es.length - s1.val) % es.length)
    (h2 : (t1.val + es.length - s1.val) % es.length < (s2.val + es.length - s1.val) % es.length)
    (h3 : (s2.val + es.length - s1.val) % es.length < (t2.val + es.length - s1.val) % es.length)
    (h4 : (t2.val + es.length - s1.val) % es.length < es.length)
    (hQ1_ends :
      (Q1.ia = t1 ∧ Q1.ib = (if rev2 then t2 else s2)) ∨
      (Q1.ia = (if rev2 then t2 else s2) ∧ Q1.ib = t1))
    (hQ2_ends :
      (Q2.ia = (if rev2 then s2 else t2) ∧ Q2.ib = s1) ∨
      (Q2.ia = s1 ∧ Q2.ib = (if rev2 then s2 else t2)))
    (hQ_disj : ∀ u1 u2, Q1.extVert = some u1 → Q2.extVert = some u2 → u1 ≠ u2)
    (hpar_tot : Even ((t1.val + es.length - s1.val) % es.length +
      ((t2.val + es.length - s1.val) % es.length - (s2.val + es.length - s1.val) % es.length) +
      Q1.edges.length + Q2.edges.length))
    (hlen_tot : (t1.val + es.length - s1.val) % es.length +
      ((t2.val + es.length - s1.val) % es.length - (s2.val + es.length - s1.val) % es.length) +
      Q1.edges.length + Q2.edges.length < es.length) :
    False := by
  let L := es.length
  have hvl : vs.length = L := hcyc.1.2.1.symm
  have hL_pos : 0 < L := by omega
  have hmod_lt : ∀ m, m % L < vs.length := fun m => hvl.symm ▸ Nat.mod_lt m hL_pos
  let o_t1 := (t1.val + L - s1.val) % L
  let o_s2 := (s2.val + L - s1.val) % L
  let o_t2 := (t2.val + L - s1.val) % L
  have h1' : 1 ≤ o_t1 := h1
  have h2' : o_t1 < o_s2 := h2
  have h3' : o_s2 < o_t2 := h3
  have h4' : o_t2 < L := h4
  have hpar_tot' : Even (o_t1 + (o_t2 - o_s2) + Q1.edges.length + Q2.edges.length) := hpar_tot
  have hlen_tot' : o_t1 + (o_t2 - o_s2) + Q1.edges.length + Q2.edges.length < L := hlen_tot
  have hs1_lt : s1.val < L := hvl ▸ s1.isLt
  have ht1_lt : t1.val < L := hvl ▸ t1.isLt
  have hs2_lt : s2.val < L := hvl ▸ s2.isLt
  have ht2_lt : t2.val < L := hvl ▸ t2.isLt
  let a2_start := if rev2 then t2 else s2
  let a2_end := if rev2 then s2 else t2
  have horient : ∀ (Q : ShortExtPath G W vs es) (a b : Fin vs.length),
      ((Q.ia = a ∧ Q.ib = b) ∨ (Q.ia = b ∧ Q.ib = a)) →
      ∃ (qv : List (Fin n)) (qe : List (Fin m)),
        qe.length = Q.edges.length ∧ qe.length = qv.length + 1 ∧
        qv.Nodup ∧ qe.Nodup ∧ (∀ v ∈ qv, v ∈ W ∧ v ∉ vs) ∧
        (∀ v ∈ qv, Q.extVert = some v) ∧
        (∀ f ∈ qe, f ∉ es) ∧
        match qv, qe with
        | [], [e] => G.joins e (vs.get a) (vs.get b)
        | [u], [e1, e2] => G.joins e1 (vs.get a) u ∧ G.joins e2 u (vs.get b)
        | _, _ => False := by
    intro Q a b hends
    cases hopt : Q.extVert with
    | none =>
        have hs := Q.hspec; rw [hopt] at hs; obtain ⟨e, hed, hen, hjo⟩ := hs
        refine ⟨[], [e], by simp [hed], rfl, List.nodup_nil, List.nodup_singleton e,
          by simp, by simp, by simp [hen], ?_⟩
        rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hjo
        · exact joins_symm.mp hjo
    | some u =>
        have hs := Q.hspec; rw [hopt] at hs; obtain ⟨e1, e2, hed, hene, huW, hu_nC, hj1, hj2⟩ := hs
        have hnot_es : ∀ f z, G.joins f z u → f ∉ es := fun f z hj hf => by
          obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hf
          have hcj := hcyc.1.2.2.2.2 idx.val (by omega) idx.isLt; rw [hidx] at hcj
          have hboth : G.u f ∈ vs ∧ G.v f ∈ vs := by
            rcases hcj with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
              exact ⟨by rw [h1']; exact List.get_mem _ _, by rw [h2']; exact List.get_mem _ _⟩
          rcases hj with ⟨_, h2'⟩ | ⟨h1', _⟩ <;> [exact hu_nC (h2' ▸ hboth.2); exact hu_nC (h1' ▸ hboth.1)]
        rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨[u], [e1, e2], by simp [hed], rfl, List.nodup_singleton u,
            by simp [hene], by simp [huW, hu_nC], by simp,
            by simp [hnot_es e1 _ hj1, hnot_es e2 _ (joins_symm.mp hj2)], ⟨hj1, hj2⟩⟩
        · refine ⟨[u], [e2, e1], by simp [hed], rfl, List.nodup_singleton u,
            by simp [hene.symm], by simp [huW, hu_nC], by simp,
            by simp [hnot_es e1 _ hj1, hnot_es e2 _ (joins_symm.mp hj2)], ⟨joins_symm.mp hj2, joins_symm.mp hj1⟩⟩
  obtain ⟨qv1, qe1, hq1l, hq1v, hq1nd, hq1end, hq1W, hq1ex, hq1nes, hq1j⟩ := horient Q1 t1 a2_start hQ1_ends
  obtain ⟨qv2, qe2, hq2l, hq2v, hq2nd, hq2end, hq2W, hq2ex, hq2nes, hq2j⟩ := horient Q2 a2_end s1 hQ2_ends
  let d1 := o_t1
  let d2 := o_t2 - o_s2
  let arcV1 := (List.range (d1 + 1)).map fun k => vs.get ⟨(s1.val + k) % L, hmod_lt _⟩
  let arcE1 := (List.range d1).map fun k => es.get ⟨(s1.val + k) % L, Nat.mod_lt _ hL_pos⟩
  let arcV2f := (List.range (d2 + 1)).map fun k => vs.get ⟨(s1.val + o_s2 + k) % L, hmod_lt _⟩
  let arcE2f := (List.range d2).map fun k => es.get ⟨(s1.val + o_s2 + k) % L, Nat.mod_lt _ hL_pos⟩
  let arcV2 := if rev2 then arcV2f.reverse else arcV2f
  let arcE2 := if rev2 then arcE2f.reverse else arcE2f
  have harcV2_len : arcV2.length = d2 + 1 := by dsimp only [arcV2, arcV2f]; split_ifs <;> simp
  have harcE2_len : arcE2.length = d2 := by dsimp only [arcE2, arcE2f]; split_ifs <;> simp
  let vs' := arcV1 ++ qv1 ++ arcV2 ++ qv2
  let es' := arcE1 ++ qe1 ++ arcE2 ++ qe2
  have hvs'_len : vs'.length = d1 + 1 + qv1.length + (d2 + 1) + qv2.length := by
    simp [vs', arcV1, harcV2_len]; omega
  have hes'_len : es'.length = d1 + qe1.length + d2 + qe2.length := by
    simp [es', arcE1, harcE2_len]; omega
  have hlen_eq : vs'.length = es'.length := by omega
  have hge4 : 4 ≤ vs'.length := by
    rcases hpar_tot with ⟨k, hk⟩
    have : 2 ≤ vs'.length := by omega
    omega
  have hoff_inj : ∀ a b, a < L → b < L → (s1.val + a) % L = (s1.val + b) % L → a = b := by
    intro a b ha hb hm
    rw [mod_add_eq_ite hs1_lt ha, mod_add_eq_ite hs1_lt hb] at hm
    split_ifs at hm <;> omega
  have hrec_off : ∀ (x : Fin vs.length), (s1.val + (x.val + L - s1.val) % L) % L = x.val := by
    intro x; have hx : x.val < L := hvl ▸ x.isLt
    have hsub := mod_sub_eq_ite hs1_lt hx
    have hlt : (x.val + L - s1.val) % L < L := Nat.mod_lt _ hL_pos
    rw [mod_add_eq_ite hs1_lt hlt, hsub]; split_ifs <;> omega
  have harcV1_nd : arcV1.Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb heq; rw [List.mem_range] at ha hb
    exact hoff_inj a b (by omega) (by omega) (congrArg Fin.val (List.nodup_iff_injective_get.mp hcyc.1.2.2.1 heq))
  have harcV2f_nd : arcV2f.Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb heq; rw [List.mem_range] at ha hb
    have h := hoff_inj (o_s2 + a) (o_s2 + b) (by omega) (by omega)
      (by simpa [add_assoc] using congrArg Fin.val (List.nodup_iff_injective_get.mp hcyc.1.2.2.1 heq))
    omega
  have harcV2_nd : arcV2.Nodup := by
    dsimp only [arcV2]; split_ifs
    · exact List.nodup_reverse.mpr harcV2f_nd
    · exact harcV2f_nd
  have harcV2_mem : ∀ v, v ∈ arcV2 ↔ v ∈ arcV2f := fun v => by dsimp only [arcV2]; split_ifs <;> simp
  have harcV_disj : ∀ v ∈ arcV1, v ∉ arcV2 := by
    intro v hv1 hv2
    rcases List.mem_map.mp hv1 with ⟨a, ha, rfl⟩
    rcases List.mem_map.mp ((harcV2_mem _).mp hv2) with ⟨b, hb, heq⟩
    rw [List.mem_range] at ha hb
    have h := hoff_inj (o_s2 + b) a (by omega) (by omega)
      (by simpa [add_assoc] using congrArg Fin.val (List.nodup_iff_injective_get.mp hcyc.1.2.2.1 heq))
    omega
  have hqv_disj : ∀ v ∈ qv1, v ∉ qv2 := fun v hv1 hv2 => hQ_disj v v (hq1ex v hv1) (hq2ex v hv2) rfl
  have hvs'_nd : vs'.Nodup := by
    dsimp only [vs']
    rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨harcV1_nd, hq1nd, fun a ha b hb heq => by
      subst heq; rcases List.mem_map.mp ha with ⟨k, _, rfl⟩; exact (hq1W _ hb).2 (List.get_mem _ _)⟩,
      harcV2_nd, fun a ha b hb heq => by
        subst heq; rcases List.mem_append.mp ha with h1' | h2'
        · exact harcV_disj a h1' hb
        · rcases List.mem_map.mp ((harcV2_mem _).mp hb) with ⟨k, _, rfl⟩; exact (hq1W _ h2').2 (List.get_mem _ _)⟩,
      hq2nd, fun a ha b hb heq => by
        subst heq
        rcases List.mem_append.mp ha with ha1 | ha2
        · rcases List.mem_append.mp ha1 with h1' | h2'
          · rcases List.mem_map.mp h1' with ⟨k, _, rfl⟩; exact (hq2W _ hb).2 (List.get_mem _ _)
          · exact hqv_disj a h2' hb
        · rcases List.mem_map.mp ((harcV2_mem _).mp ha2) with ⟨k, _, rfl⟩; exact (hq2W _ hb).2 (List.get_mem _ _)⟩
  have harcE1_nd : arcE1.Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb heq; rw [List.mem_range] at ha hb
    exact hoff_inj a b (by omega) (by omega) (congrArg Fin.val (List.nodup_iff_injective_get.mp hcyc.1.2.2.2.1 heq))
  have harcE2f_nd : arcE2f.Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb heq; rw [List.mem_range] at ha hb
    have h := hoff_inj (o_s2 + a) (o_s2 + b) (by omega) (by omega)
      (by simpa [add_assoc] using congrArg Fin.val (List.nodup_iff_injective_get.mp hcyc.1.2.2.2.1 heq))
    omega
  have harcE2_nd : arcE2.Nodup := by
    dsimp only [arcE2]; split_ifs
    · exact List.nodup_reverse.mpr harcE2f_nd
    · exact harcE2f_nd
  have harcE2_mem : ∀ f, f ∈ arcE2 ↔ f ∈ arcE2f := fun f => by dsimp only [arcE2]; split_ifs <;> simp
  have harcE_disj : ∀ f ∈ arcE1, f ∉ arcE2 := by
    intro f hf1 hf2
    rcases List.mem_map.mp hf1 with ⟨a, ha, rfl⟩
    rcases List.mem_map.mp ((harcE2_mem _).mp hf2) with ⟨b, hb, heq⟩
    rw [List.mem_range] at ha hb
    have h := hoff_inj (o_s2 + b) a (by omega) (by omega)
      (by simpa [add_assoc] using congrArg Fin.val (List.nodup_iff_injective_get.mp hcyc.1.2.2.2.1 heq))
    omega
  have h4dist : t1 ≠ s1 ∧ t1 ≠ s2 ∧ t1 ≠ t2 ∧ s2 ≠ s1 ∧ t2 ≠ s1 ∧ s2 ≠ t2 := by
    have hne_of_off : ∀ x y : Fin vs.length, (x.val + L - s1.val) % L ≠ (y.val + L - s1.val) % L → x ≠ y :=
      fun x y hne heq => hne (by rw [heq])
    have hs1_off : (s1.val + L - s1.val) % L = 0 := by rw [mod_sub_eq_ite hs1_lt hs1_lt]; simp
    exact ⟨hne_of_off t1 s1 (by rw [hs1_off]; omega), hne_of_off t1 s2 (by omega),
      hne_of_off t1 t2 (by omega), hne_of_off s2 s1 (by rw [hs1_off]; omega),
      hne_of_off t2 s1 (by rw [hs1_off]; omega), hne_of_off s2 t2 (by omega)⟩
  have hqe_disj : ∀ f ∈ qe1, f ∉ qe2 := by
    intro f hf1 hf2
    have h1_ends : ∀ z, G.incVertex f z → z = vs.get t1 ∨ z = vs.get a2_start ∨ z ∈ qv1 := by
      intro z hz
      match qv1, qe1, hq1j, hf1 with
      | [], [e], hjo, hf =>
          rw [List.mem_singleton.mp hf] at hz
          rcases hjo with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rcases hz with h | h <;>
            [exact Or.inl (h.symm.trans hu); exact Or.inr (Or.inl (h.symm.trans hv));
             exact Or.inr (Or.inl (h.symm.trans hu)); exact Or.inl (h.symm.trans hv)]
      | [u], [e1, e2], ⟨hj1, hj2⟩, hf =>
          rcases List.mem_cons.mp hf with rfl | hf'
          · rcases hj1 with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rcases hz with h | h <;>
              [exact Or.inl (h.symm.trans hu); exact Or.inr (Or.inr (by rw [← h, hv]; simp));
               exact Or.inr (Or.inr (by rw [← h, hu]; simp)); exact Or.inl (h.symm.trans hv)]
          · rw [List.mem_singleton.mp hf'] at hz
            rcases hj2 with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rcases hz with h | h <;>
              [exact Or.inr (Or.inr (by rw [← h, hu]; simp)); exact Or.inr (Or.inl (h.symm.trans hv));
               exact Or.inr (Or.inl (h.symm.trans hu)); exact Or.inr (Or.inr (by rw [← h, hv]; simp))]
    have h2_exists : ∃ z, G.incVertex f z ∧ (z = vs.get a2_end ∨ z = vs.get s1 ∨ z ∈ qv2) := by
      match qv2, qe2, hq2j, hf2 with
      | [], [e], hjo, hf =>
          rw [List.mem_singleton.mp hf]
          exact ⟨vs.get a2_end, (joins_iff_inc_other.mp hjo).1, Or.inl rfl⟩
      | [u], [e1, e2], ⟨hj1, hj2⟩, hf =>
          rcases List.mem_cons.mp hf with rfl | hf'
          · exact ⟨u, (joins_iff_inc_other.mp (joins_symm.mp hj1)).1, Or.inr (Or.inr (by simp))⟩
          · rw [List.mem_singleton.mp hf']
            exact ⟨u, (joins_iff_inc_other.mp hj2).1, Or.inr (Or.inr (by simp))⟩
    obtain ⟨z, hfz, hz2⟩ := h2_exists
    have ha_ne : t1 ≠ a2_end ∧ a2_start ≠ a2_end ∧ a2_start ≠ s1 := by
      dsimp only [a2_start, a2_end]; cases rev2 <;> simp [h4dist, h4dist.2.2.2.2.2.symm]
    rcases h1_ends z hfz with rfl | rfl | hz1 <;> rcases hz2 with heq | heq | hz2m
    · exact ha_ne.1 (List.nodup_iff_injective_get.mp hcyc.1.2.2.1 heq)
    · exact h4dist.1 (List.nodup_iff_injective_get.mp hcyc.1.2.2.1 heq)
    · exact (hq2W _ hz2m).2 (List.get_mem _ _)
    · exact ha_ne.2.1 (List.nodup_iff_injective_get.mp hcyc.1.2.2.1 heq)
    · exact ha_ne.2.2 (List.nodup_iff_injective_get.mp hcyc.1.2.2.1 heq)
    · exact (hq2W _ hz2m).2 (List.get_mem _ _)
    · exact (hq1W _ hz1).2 (heq ▸ List.get_mem _ _)
    · exact (hq1W _ hz1).2 (heq ▸ List.get_mem _ _)
    · exact hqv_disj z hz1 hz2m
  have hes'_nd : es'.Nodup := by
    dsimp only [es']
    rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨harcE1_nd, hq1end, fun a ha b hb heq => by
      subst heq; rcases List.mem_map.mp ha with ⟨k, _, rfl⟩; exact hq1nes _ hb (List.get_mem _ _)⟩,
      harcE2_nd, fun a ha b hb heq => by
        subst heq; rcases List.mem_append.mp ha with h1' | h2'
        · exact harcE_disj a h1' hb
        · rcases List.mem_map.mp ((harcE2_mem _).mp hb) with ⟨k, _, rfl⟩; exact hq1nes _ h2' (List.get_mem _ _)⟩,
      hq2end, fun a ha b hb heq => by
        subst heq; rcases List.mem_append.mp ha with ha1 | ha2
        · rcases List.mem_append.mp ha1 with h1' | h2'
          · rcases List.mem_map.mp h1' with ⟨k, _, rfl⟩; exact hq2nes _ hb (List.get_mem _ _)
          · exact hqe_disj a h2' hb
        · rcases List.mem_map.mp ((harcE2_mem _).mp ha2) with ⟨k, _, rfl⟩; exact hq2nes _ hb (List.get_mem _ _)⟩
  have hs1_eq : (⟨(s1.val + 0) % L, hmod_lt _⟩ : Fin vs.length) = s1 :=
    Fin.ext (by dsimp only; simp [Nat.mod_eq_of_lt hs1_lt])
  have ht1_eq : (⟨(s1.val + d1) % L, hmod_lt _⟩ : Fin vs.length) = t1 :=
    Fin.ext (by dsimp only [d1, o_t1]; exact hrec_off t1)
  have hs2_eq : (⟨(s1.val + o_s2 + 0) % L, hmod_lt _⟩ : Fin vs.length) = s2 :=
    Fin.ext (by dsimp only [o_s2]; rw [add_zero]; exact hrec_off s2)
  have ht2_eq : (⟨(s1.val + o_s2 + d2) % L, hmod_lt _⟩ : Fin vs.length) = t2 :=
    Fin.ext (by
      dsimp only [d2, o_t2, o_s2]
      rw [show s1.val + (s2.val + L - s1.val) % L + ((t2.val + L - s1.val) % L - (s2.val + L - s1.val) % L) =
          s1.val + (t2.val + L - s1.val) % L by omega]
      exact hrec_off t2)
  have harc2_start_eq : arcV2.get ⟨0, by omega⟩ = vs.get a2_start := by
    simp only [List.get_eq_getElem, arcV2, a2_start]
    cases rev2 with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, arcV2f, List.getElem_map, List.getElem_range]
        rw [hs2_eq, List.get_eq_getElem]
    | true =>
        simp only [↓reduceIte, List.getElem_reverse, arcV2f,
          List.length_map, List.length_range, List.getElem_map, List.getElem_range]
        have hsub0 : d2 + 1 - 1 - 0 = d2 := by omega
        simp only [hsub0]; rw [ht2_eq, List.get_eq_getElem]
  have harc2_end_eq : arcV2.get ⟨d2, by omega⟩ = vs.get a2_end := by
    simp only [List.get_eq_getElem, arcV2, a2_end]
    cases rev2 with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, arcV2f, List.getElem_map, List.getElem_range]
        rw [ht2_eq, List.get_eq_getElem]
    | true =>
        simp only [↓reduceIte, List.getElem_reverse, arcV2f,
          List.length_map, List.length_range, List.getElem_map, List.getElem_range]
        have hsubd : d2 + 1 - 1 - d2 = 0 := by omega
        simp only [hsubd]; rw [hs2_eq, List.get_eq_getElem]
  have harc2_step : ∀ (t : ℕ) (ht : t < d2),
      G.joins (arcE2.get ⟨t, by omega⟩) (arcV2.get ⟨t, by omega⟩) (arcV2.get ⟨t + 1, by omega⟩) := by
    intro t ht
    simp only [List.get_eq_getElem, arcE2, arcV2]
    cases rev2 with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, arcE2f, arcV2f, List.getElem_map, List.getElem_range]
        have hnext : (⟨(s1.val + o_s2 + (t + 1)) % L, hmod_lt _⟩ : Fin vs.length) =
            ⟨((s1.val + o_s2 + t) % L + 1) % vs.length, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; change (s1.val + o_s2 + (t + 1)) % L = ((s1.val + o_s2 + t) % L + 1) % vs.length
          rw [show ((s1.val + o_s2 + t) % L + 1) % vs.length = ((s1.val + o_s2 + t) % L + 1) % L from congrArg (_ % ·) hvl,
              ← add_assoc]
          symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hnext]; exact hcyc.1.2.2.2.2 ((s1.val + o_s2 + t) % L) (hmod_lt _) (Nat.mod_lt _ hL_pos)
    | true =>
        simp only [↓reduceIte, List.getElem_reverse, arcE2f, arcV2f,
          List.length_map, List.length_range, List.getElem_map, List.getElem_range]
        have h1' : d2 + 1 - 1 - t = (d2 - 1 - t) + 1 := by omega
        have h2' : d2 + 1 - 1 - (t + 1) = d2 - 1 - t := by omega
        simp only [h1', h2']
        have hnext : (⟨(s1.val + o_s2 + (d2 - 1 - t + 1)) % L, hmod_lt _⟩ : Fin vs.length) =
            ⟨((s1.val + o_s2 + (d2 - 1 - t)) % L + 1) % vs.length, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; change (s1.val + o_s2 + (d2 - 1 - t + 1)) % L = ((s1.val + o_s2 + (d2 - 1 - t)) % L + 1) % vs.length
          rw [show ((s1.val + o_s2 + (d2 - 1 - t)) % L + 1) % vs.length = ((s1.val + o_s2 + (d2 - 1 - t)) % L + 1) % L from congrArg (_ % ·) hvl,
              ← add_assoc]
          symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hnext]
        exact joins_symm.mp (hcyc.1.2.2.2.2 ((s1.val + o_s2 + (d2 - 1 - t)) % L) (hmod_lt _) (Nat.mod_lt _ hL_pos))
  have hq1_cases : (∃ e, qv1 = [] ∧ qe1 = [e] ∧ G.joins e (vs.get t1) (vs.get a2_start)) ∨
      (∃ u e1 e2, qv1 = [u] ∧ qe1 = [e1, e2] ∧ G.joins e1 (vs.get t1) u ∧ G.joins e2 u (vs.get a2_start)) := by
    match qv1, qe1, hq1j with
    | [], [e], hjo => exact Or.inl ⟨e, rfl, rfl, hjo⟩
    | [u], [e1, e2], ⟨hj1, hj2⟩ => exact Or.inr ⟨u, e1, e2, rfl, rfl, hj1, hj2⟩
  have hq2_cases : (∃ e, qv2 = [] ∧ qe2 = [e] ∧ G.joins e (vs.get a2_end) (vs.get s1)) ∨
      (∃ u e1 e2, qv2 = [u] ∧ qe2 = [e1, e2] ∧ G.joins e1 (vs.get a2_end) u ∧ G.joins e2 u (vs.get s1)) := by
    match qv2, qe2, hq2j with
    | [], [e], hjo => exact Or.inl ⟨e, rfl, rfl, hjo⟩
    | [u], [e1, e2], ⟨hj1, hj2⟩ => exact Or.inr ⟨u, e1, e2, rfl, rfl, hj1, hj2⟩
  have hstep' : ∀ (k : ℕ) (hk : k < es'.length),
      G.joins (es'.get ⟨k, hk⟩) (vs'.get ⟨k, by omega⟩)
        (vs'.get ⟨(k + 1) % vs'.length, Nat.mod_lt _ (by omega)⟩) := by
    intro k hk
    by_cases hc1 : k < d1
    · have he_k : es'.get ⟨k, hk⟩ = es.get ⟨(s1.val + k) % L, Nat.mod_lt _ hL_pos⟩ := by
        dsimp only [es']
        rw [list_get_append_left (by simp [arcE1, harcE2_len]; omega),
            list_get_append_left (by simp [arcE1]; omega),
            list_get_append_left (by simp [arcE1]; omega)]
        simp [arcE1]
      have hmod : (k + 1) % vs'.length = k + 1 := Nat.mod_eq_of_lt (by omega)
      have hv_k : vs'.get ⟨k, by omega⟩ = vs.get ⟨(s1.val + k) % L, hmod_lt _⟩ := by
        dsimp only [vs']
        rw [list_get_append_left (by simp [arcV1, harcV2_len]; omega),
            list_get_append_left (by simp [arcV1]; omega),
            list_get_append_left (by simp [arcV1]; omega)]
        simp [arcV1]
      have hv_k1 : vs'.get ⟨(k + 1) % vs'.length, Nat.mod_lt _ (by omega)⟩ =
          vs.get ⟨((s1.val + k) % L + 1) % vs.length, Nat.mod_lt _ (by omega)⟩ := by
        rw [show (⟨(k + 1) % vs'.length, _⟩ : Fin vs'.length) = ⟨k + 1, by omega⟩ from Fin.ext hmod]
        dsimp only [vs']
        rw [list_get_append_left (by simp [arcV1, harcV2_len]; omega),
            list_get_append_left (by simp [arcV1]; omega),
            list_get_append_left (by simp [arcV1]; omega)]
        simp only [arcV1, list_get_map, list_get_range]
        congr 1; apply Fin.ext; change (s1.val + (k + 1)) % L = ((s1.val + k) % L + 1) % vs.length
        rw [show ((s1.val + k) % L + 1) % vs.length = ((s1.val + k) % L + 1) % L from congrArg (_ % ·) hvl,
            ← add_assoc]
        symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [he_k, hv_k, hv_k1]; exact hcyc.1.2.2.2.2 ((s1.val + k) % L) (hmod_lt _) (Nat.mod_lt _ hL_pos)
    · by_cases hc2 : k < d1 + qe1.length
      · have hmod : (k + 1) % vs'.length = k + 1 := Nat.mod_eq_of_lt (by omega)
        rw [show (⟨(k + 1) % vs'.length, _⟩ : Fin vs'.length) = ⟨k + 1, by omega⟩ from Fin.ext hmod]
        rcases hq1_cases with ⟨e, hqv1_eq, hqe1_eq, hjo⟩ | ⟨u, e1, e2, hqv1_eq, hqe1_eq, hj1, hj2⟩
        · have hke : k = d1 := by simp [hqe1_eq] at hc2; omega
          have he_k : es'.get ⟨k, hk⟩ = e := by
            dsimp only [es']
            rw [list_get_append_left (by simp [arcE1, harcE2_len, hqe1_eq]; omega),
              list_get_append_left (by simp [arcE1, hqe1_eq]; omega),
              list_get_append_right (by simp [arcE1]; omega)]
            simp [arcE1, hqe1_eq, hke]
          have hv_k : vs'.get ⟨k, by omega⟩ = vs.get t1 := by
            dsimp only [vs']
            rw [list_get_append_left (by simp [arcV1, harcV2_len, hqv1_eq]; omega),
              list_get_append_left (by simp [arcV1, hqv1_eq]; omega),
              list_get_append_left (by simp [arcV1]; omega)]
            simp only [arcV1, list_get_map, list_get_range, hke]; rw [ht1_eq]
          have hv_k1 : vs'.get ⟨k + 1, by omega⟩ = vs.get a2_start := by
            dsimp only [vs']
            rw [list_get_append_left (by simp [arcV1, harcV2_len, hqv1_eq]; omega),
              list_get_append_right (by simp [arcV1, hqv1_eq]; omega)]
            have hidx0 : (⟨k + 1 - (arcV1 ++ qv1).length, by simp [arcV1, harcV2_len, hqv1_eq]; omega⟩ : Fin arcV2.length) = ⟨0, by omega⟩ :=
              Fin.ext (by simp [arcV1, hqv1_eq, hke])
            rw [hidx0, harc2_start_eq]
          rw [he_k, hv_k, hv_k1]; exact hjo
        · by_cases hk0 : k = d1
          · have he_k : es'.get ⟨k, hk⟩ = e1 := by
              dsimp only [es']
              rw [list_get_append_left (by simp [arcE1, harcE2_len, hqe1_eq]; omega),
                list_get_append_left (by simp [arcE1, hqe1_eq]; omega),
                list_get_append_right (by simp [arcE1]; omega)]
              simp [arcE1, hqe1_eq, hk0]
            have hv_k : vs'.get ⟨k, by omega⟩ = vs.get t1 := by
              dsimp only [vs']
              rw [list_get_append_left (by simp [arcV1, harcV2_len, hqv1_eq]; omega),
                list_get_append_left (by simp [arcV1, hqv1_eq]; omega),
                list_get_append_left (by simp [arcV1]; omega)]
              simp only [arcV1, list_get_map, list_get_range, hk0]; rw [ht1_eq]
            have hv_k1 : vs'.get ⟨k + 1, by omega⟩ = u := by
              dsimp only [vs']
              rw [list_get_append_left (by simp [arcV1, harcV2_len, hqv1_eq]; omega),
                list_get_append_left (by simp [arcV1, hqv1_eq]; omega),
                list_get_append_right (by simp [arcV1]; omega)]
              simp [arcV1, hqv1_eq, hk0]
            rw [he_k, hv_k, hv_k1]; exact hj1
          · have hke : k = d1 + 1 := by simp [hqe1_eq] at hc2; omega
            have he_k : es'.get ⟨k, hk⟩ = e2 := by
              dsimp only [es']
              rw [list_get_append_left (by simp [arcE1, harcE2_len, hqe1_eq]; omega),
                list_get_append_left (by simp [arcE1, hqe1_eq]; omega),
                list_get_append_right (by simp [arcE1]; omega)]
              simp [arcE1, hqe1_eq, hke]
            have hv_k : vs'.get ⟨k, by omega⟩ = u := by
              dsimp only [vs']
              rw [list_get_append_left (by simp [arcV1, harcV2_len, hqv1_eq]; omega),
                list_get_append_left (by simp [arcV1, hqv1_eq]; omega),
                list_get_append_right (by simp [arcV1]; omega)]
              simp [arcV1, hqv1_eq, hke]
            have hv_k1 : vs'.get ⟨k + 1, by omega⟩ = vs.get a2_start := by
              dsimp only [vs']
              rw [list_get_append_left (by simp [arcV1, harcV2_len, hqv1_eq]; omega),
                list_get_append_right (by simp [arcV1, hqv1_eq]; omega)]
              have hidx0 : (⟨k + 1 - (arcV1 ++ qv1).length, by simp [arcV1, harcV2_len, hqv1_eq]; omega⟩ : Fin arcV2.length) = ⟨0, by omega⟩ :=
                Fin.ext (by simp [arcV1, hqv1_eq, hke])
              rw [hidx0, harc2_start_eq]
            rw [he_k, hv_k, hv_k1]; exact hj2
      · by_cases hc3 : k < d1 + qe1.length + d2
        · let t := k - (d1 + qe1.length)
          have ht_lt : t < d2 := by omega
          have hmod : (k + 1) % vs'.length = k + 1 := Nat.mod_eq_of_lt (by omega)
          have he_k : es'.get ⟨k, hk⟩ = arcE2.get ⟨t, by omega⟩ := by
            dsimp only [es']
            rw [list_get_append_left (by simp [arcE1, harcE2_len]; omega),
                list_get_append_right (by simp [arcE1]; omega)]
            congr 1; exact Fin.ext (by simp [arcE1, t])
          have hv_k : vs'.get ⟨k, by omega⟩ = arcV2.get ⟨t, by omega⟩ := by
            dsimp only [vs']
            rw [list_get_append_left (by simp [arcV1, harcV2_len]; omega),
                list_get_append_right (by simp [arcV1]; omega)]
            congr 1; exact Fin.ext (by simp [arcV1, t]; omega)
          have hv_k1 : vs'.get ⟨(k + 1) % vs'.length, Nat.mod_lt _ (by omega)⟩ =
              arcV2.get ⟨t + 1, by omega⟩ := by
            rw [show (⟨(k + 1) % vs'.length, _⟩ : Fin vs'.length) = ⟨k + 1, by omega⟩ from Fin.ext hmod]
            dsimp only [vs']
            rw [list_get_append_left (by simp [arcV1, harcV2_len]; omega),
                list_get_append_right (by simp [arcV1]; omega)]
            congr 1; exact Fin.ext (by simp [arcV1, t]; omega)
          rw [he_k, hv_k, hv_k1]; exact harc2_step t ht_lt
        · rcases hq2_cases with ⟨e, hqv2_eq, hqe2_eq, hjo⟩ | ⟨u, e1, e2, hqv2_eq, hqe2_eq, hj1, hj2⟩
          · have hke : k = d1 + qe1.length + d2 := by simp [es', arcE1, harcE2_len, hqe2_eq] at hk; omega
            have hwrap : (k + 1) % vs'.length = 0 := by
              rw [show k + 1 = vs'.length by simp [vs', arcV1, harcV2_len, hqv2_eq]; omega]; exact Nat.mod_self _
            have he_k : es'.get ⟨k, hk⟩ = e := by
              dsimp only [es']; rw [list_get_append_right (by simp [arcE1, harcE2_len]; omega)]
              simp [arcE1, harcE2_len, hqe2_eq, hke]
            have hv_k : vs'.get ⟨k, by omega⟩ = vs.get a2_end := by
              dsimp only [vs']; rw [list_get_append_left (by simp [arcV1, harcV2_len]; omega),
                list_get_append_right (by simp [arcV1]; omega)]
              have hidx : (⟨k - (arcV1 ++ qv1).length, by simp [arcV1, harcV2_len]; omega⟩ : Fin arcV2.length) = ⟨d2, by omega⟩ :=
                Fin.ext (by simp [arcV1]; omega)
              rw [hidx, harc2_end_eq]
            have hv_k1 : vs'.get ⟨(k + 1) % vs'.length, Nat.mod_lt _ (by omega)⟩ = vs.get s1 := by
              rw [show (⟨(k + 1) % vs'.length, _⟩ : Fin vs'.length) = ⟨0, by omega⟩ from Fin.ext hwrap]
              dsimp only [vs']; rw [list_get_append_left (by simp [arcV1, harcV2_len]),
                list_get_append_left (by simp [arcV1]), list_get_append_left (by simp [arcV1])]
              simp only [arcV1, list_get_map, list_get_range]; rw [hs1_eq]
            rw [he_k, hv_k, hv_k1]; exact hjo
          · by_cases hk0 : k = d1 + qe1.length + d2
            · have hmod : (k + 1) % vs'.length = k + 1 := Nat.mod_eq_of_lt (by simp [vs', arcV1, harcV2_len, hqv2_eq]; omega)
              have he_k : es'.get ⟨k, hk⟩ = e1 := by
                dsimp only [es']; rw [list_get_append_right (by simp [arcE1, harcE2_len]; omega)]
                have hsub : k - (arcE1 ++ qe1 ++ arcE2).length = 0 := by simp [arcE1, harcE2_len]; omega
                rw [show (⟨k - (arcE1 ++ qe1 ++ arcE2).length, by simp [arcE1, harcE2_len, hqe2_eq]; omega⟩ : Fin qe2.length) =
                    ⟨0, by simp [hqe2_eq]⟩ from Fin.ext hsub]
                simp [hqe2_eq]
              have hv_k : vs'.get ⟨k, by omega⟩ = vs.get a2_end := by
                dsimp only [vs']; rw [list_get_append_left (by simp [arcV1, harcV2_len]; omega),
                  list_get_append_right (by simp [arcV1]; omega)]
                have hidx : (⟨k - (arcV1 ++ qv1).length, by simp [arcV1, harcV2_len]; omega⟩ : Fin arcV2.length) = ⟨d2, by omega⟩ :=
                  Fin.ext (by simp [arcV1]; omega)
                rw [hidx, harc2_end_eq]
              have hv_k1 : vs'.get ⟨(k + 1) % vs'.length, Nat.mod_lt _ (by omega)⟩ = u := by
                rw [show (⟨(k + 1) % vs'.length, _⟩ : Fin vs'.length) =
                    ⟨k + 1, by simp [vs', arcV1, harcV2_len, hqv2_eq]; omega⟩ from Fin.ext hmod]
                dsimp only [vs']; rw [list_get_append_right (by simp [arcV1, harcV2_len]; omega)]
                simp [arcV1, harcV2_len, hqv2_eq, hk0]
              rw [he_k, hv_k, hv_k1]; exact hj1
            · have hke : k = d1 + qe1.length + d2 + 1 := by simp [es', arcE1, harcE2_len, hqe2_eq] at hk; omega
              have hwrap : (k + 1) % vs'.length = 0 := by
                rw [show k + 1 = vs'.length by simp [vs', arcV1, harcV2_len, hqv2_eq]; omega]; exact Nat.mod_self _
              have he_k : es'.get ⟨k, hk⟩ = e2 := by
                dsimp only [es']; rw [list_get_append_right (by simp [arcE1, harcE2_len]; omega)]
                have hsub : k - (arcE1 ++ qe1 ++ arcE2).length = 1 := by simp [arcE1, harcE2_len]; omega
                rw [show (⟨k - (arcE1 ++ qe1 ++ arcE2).length, by simp [arcE1, harcE2_len, hqe2_eq]; omega⟩ : Fin qe2.length) =
                    ⟨1, by simp [hqe2_eq]⟩ from Fin.ext hsub]
                simp [hqe2_eq]
              have hv_k : vs'.get ⟨k, by omega⟩ = u := by
                dsimp only [vs']; rw [list_get_append_right (by simp [arcV1, harcV2_len]; omega)]
                simp [arcV1, harcV2_len, hqv2_eq, hke]
              have hv_k1 : vs'.get ⟨(k + 1) % vs'.length, Nat.mod_lt _ (by omega)⟩ = vs.get s1 := by
                rw [show (⟨(k + 1) % vs'.length, _⟩ : Fin vs'.length) = ⟨0, by omega⟩ from Fin.ext hwrap]
                dsimp only [vs']; rw [list_get_append_left (by simp [arcV1, harcV2_len]),
                  list_get_append_left (by simp [arcV1]), list_get_append_left (by simp [arcV1])]
                simp only [arcV1, list_get_map, list_get_range]; rw [hs1_eq]
              rw [he_k, hv_k, hv_k1]; exact hj2
  have hvs'W : ∀ v ∈ vs', v ∈ W := fun v hv => by
    dsimp only [vs'] at hv
    rcases List.mem_append.mp hv with ha | hb
    · rcases List.mem_append.mp ha with hb1 | hb2
      · rcases List.mem_append.mp hb1 with h1' | h2'
        · rcases List.mem_map.mp h1' with ⟨k, _, rfl⟩; exact hvsW _ (List.get_mem _ _)
        · exact (hq1W v h2').1
      · rcases List.mem_map.mp ((harcV2_mem _).mp hb2) with ⟨k, _, rfl⟩; exact hvsW _ (List.get_mem _ _)
    · exact (hq2W v hb).1
  have heven_vs' : Even vs'.length := by
    rw [hlen_eq, hes'_len, hq1l, hq2l]
    have heq_len : d1 + Q1.edges.length + d2 + Q2.edges.length = d1 + d2 + Q1.edges.length + Q2.edges.length := by omega
    rw [heq_len]; exact hpar_tot
  have hgt := hshort vs' es' hvs'W ⟨⟨by omega, hlen_eq.symm, hvs'_nd, hes'_nd, fun k _ hk => hstep' k hk⟩, hge4, heven_vs'⟩
  omega

/-- **Section 2.3 Chords & Two-Edge Ears Uniqueness (`ℓ ≥ 10`)** (lines 626–638):
If `C = (vs, es)` is a shortest simple even cycle of length `ℓ ≥ 10` in a cubic, simple,
triangle-free subgraph `G[W]`, there cannot exist TWO distinct `ShortExtPath`s `P₁, P₂`
(i.e. distinct edge sets)!
Proof covers ALL three cases:
1. Two ears sharing their internal vertex `u` -> 3 attachments at `u` (`r = 0`), contradicting `eq:triple`!
2. Disjoint paths whose endpoints **interlace** on `C`: the smaller alternating arc pair has
   length `≤ ℓ/2`, closing with `P₁, P₂` into an even cycle of length `≤ ℓ/2 + 4 < ℓ`!
3. Disjoint paths whose endpoints **do not interlace** on `C`: simultaneously replacing both
   disjoint cycle arcs by `P₁, P₂` shortens `C` by `≥ 2` while preserving parity -> even cycle `< ℓ`! -/
theorem at_most_one_shortExtPath {G : Multigraph n m} (hcubic : G.IsCubic)
    {W : Finset (Fin n)} {vs : List (Fin n)} {es : List (Fin m)}
    (hcyc : G.IsSimpleEvenCycle vs es) (hL10 : 10 ≤ es.length)
    (hvsW : ∀ v ∈ vs, v ∈ W) (hsimp : IsSimpleTriangleFreeOn G W)
    (hshort : HasNoShortEvenCycleOn G W (es.length - 1))
    (P₁ P₂ : ShortExtPath G W vs es)
    (hdiff : P₁.edges.toFinset ≠ P₂.edges.toFinset) :
    False := by
  let L := es.length
  have hvl : vs.length = L := hcyc.1.2.1.symm
  have hL_even : Even L := by rw [← hvl]; exact hcyc.2.2
  have hL_pos : 0 < L := by omega
  have hP1_par := shortExtPath_parity_and_arcs hcyc (by omega) hvsW hsimp hshort P₁
  have hP2_par := shortExtPath_parity_and_arcs hcyc (by omega) hvsW hsimp hshort P₂
  have hnot_same_u : ∀ u, P₁.extVert = some u → P₂.extVert = some u → False := by
    intro u hu1 hu2
    have hs1 := P₁.hspec; rw [hu1] at hs1; obtain ⟨e1a, e1b, hed1, hne1, huW, hu_nC, hj1a, hj1b⟩ := hs1
    have hs2 := P₂.hspec; rw [hu2] at hs2; obtain ⟨e2a, e2b, hed2, hne2, _, _, hj2a, hj2b⟩ := hs2
    have hcard_ge3 : 3 ≤ ({e1a, e1b, e2a, e2b} : Finset (Fin m)).card := by
      have hne_set : ({e1a, e1b} : Finset (Fin m)) ≠ {e2a, e2b} := by
        simpa [hed1, hed2] using hdiff
      have hsub_u : ({e1a, e1b} : Finset (Fin m)) ⊆ {e1a, e1b, e2a, e2b} := by
        intro x hx; simp at hx ⊢; tauto
      have hc1 : ({e1a, e1b} : Finset (Fin m)).card = 2 := Finset.card_pair hne1
      have hc2 : ({e2a, e2b} : Finset (Fin m)).card = 2 := Finset.card_pair hne2
      by_contra hlt3
      have hle2 : ({e1a, e1b, e2a, e2b} : Finset (Fin m)).card ≤ 2 := by omega
      have heq1 := Finset.eq_of_subset_of_card_le hsub_u (by omega)
      have hsub2 : ({e2a, e2b} : Finset (Fin m)) ⊆ {e1a, e1b, e2a, e2b} := by
        intro x hx; simp at hx ⊢; tauto
      have heq2 := Finset.eq_of_subset_of_card_le hsub2 (by omega)
      exact hne_set (heq1.trans heq2.symm)
    have hsub_att : ({e1a, e1b, e2a, e2b} : Finset (Fin m)) ⊆ G.edgesBetween {u} vs.toFinset := by
      intro f hf
      have hmk : ∀ g i, G.joins g (vs.get i) u ∨ G.joins g u (vs.get i) → g ∈ G.edgesBetween {u} vs.toFinset := by
        intro g i hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hiC : vs.get i ∈ vs.toFinset := List.mem_toFinset.mpr (List.get_mem _ _)
        rcases hj with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inr ⟨h2.symm ▸ Finset.mem_singleton_self u, h1.symm ▸ hiC⟩
        · exact Or.inl ⟨h1.symm ▸ Finset.mem_singleton_self u, h2.symm ▸ hiC⟩
        · exact Or.inl ⟨h1.symm ▸ Finset.mem_singleton_self u, h2.symm ▸ hiC⟩
        · exact Or.inr ⟨h2.symm ▸ Finset.mem_singleton_self u, h1.symm ▸ hiC⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with h | h | h | h <;> rw [h]
      · exact hmk e1a P₁.ia (Or.inl hj1a)
      · exact hmk e1b P₁.ib (Or.inr hj1b)
      · exact hmk e2a P₂.ia (Or.inl hj2a)
      · exact hmk e2b P₂.ib (Or.inr hj2b)
    have hdisj_u : Disjoint ({u} : Finset (Fin n)) vs.toFinset :=
      Finset.disjoint_singleton_left.mpr (by simp [hu_nC])
    have h3 : 3 ≤ (G.edgesBetween {u} vs.toFinset).card := hcard_ge3.trans (Finset.card_le_card hsub_att)
    obtain ⟨S3, hS3_sub, hS3_card⟩ := Finset.exists_subset_card_eq h3
    let eEq : Fin 3 ≃ {f : Fin m // f ∈ S3} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS3_card])).symm
    let f3 : Fin 3 → Fin m := fun k => (eEq k).val
    have hf3_att : ∀ k, f3 k ∈ G.edgesBetween {u} vs.toFinset := fun k => hS3_sub (eEq k).property
    have hf3_inj : Function.Injective f3 := fun a b hab => eEq.injective (Subtype.ext hab)
    have hpos_ex : ∀ k : Fin 3, ∃ idx : Fin vs.length, G.joins (f3 k) (vs.get idx) u := fun k => by
      rcases (Finset.mem_filter.mp (hf3_att k)).2 with ⟨hu1', hvC⟩ | ⟨hv1', huC⟩
      · obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hvC)
        exact ⟨idx, Or.inr ⟨Finset.mem_singleton.mp hu1', hidx.symm⟩⟩
      · obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp huC)
        exact ⟨idx, Or.inl ⟨hidx.symm, Finset.mem_singleton.mp hv1'⟩⟩
    let pos3 : Fin 3 → Fin vs.length := fun k => (hpos_ex k).choose
    have hpos3_inj : Function.Injective pos3 := fun a b hab => by
      have ha : G.joins (f3 a) (vs.get (pos3 a)) u := (hpos_ex a).choose_spec
      have hb : G.joins (f3 b) (vs.get (pos3 b)) u := (hpos_ex b).choose_spec
      rw [hab] at ha
      have heq := (attachment_ends_distinct hcubic hcyc.1 {u} hdisj_u).1 (f3 a) (hf3_att a) (f3 b) (hf3_att b)
        (vs.get (pos3 b)) (List.mem_toFinset.mpr (List.get_mem _ _))
        (joins_iff_inc_other.mp ha).1 (joins_iff_inc_other.mp hb).1
      exact hf3_inj heq
    exact three_close_attachments_impossible hcyc hvsW (Finset.singleton_subset_iff.mpr huW) hdisj_u
      hshort 0 (by omega) (fun _ => u) f3 pos3 (fun _ => 0) hpos3_inj hf3_inj
      (fun k => (hpos_ex k).choose_spec)
      (fun p q _ => ⟨[u], [], rfl, List.nodup_singleton u, List.nodup_nil, by simp, rfl, rfl,
        fun i hi => by simp at hi, le_rfl, ⟨0, rfl⟩⟩)
  have hdisj_ext : ∀ u₁ u₂, P₁.extVert = some u₁ → P₂.extVert = some u₂ → u₁ ≠ u₂ :=
    fun u₁ u₂ h1 h2 heq => hnot_same_u u₁ h1 (heq ▸ h2)
  have hends_disj : P₁.ia ≠ P₂.ia ∧ P₁.ia ≠ P₂.ib ∧ P₁.ib ≠ P₂.ia ∧ P₁.ib ≠ P₂.ib := by
    have hno_share : ∀ (i1 : Fin vs.length) (e1 : Fin m),
        e1 ∉ es → G.incVertex e1 (vs.get i1) →
        (P₁.extVert = none ∧ P₁.edges = [e1] ∨ ∃ u1, P₁.extVert = some u1 ∧ u1 ∉ vs ∧ G.joins e1 (vs.get i1) u1) →
        ∀ (i2 : Fin vs.length) (e2 : Fin m),
        e2 ∉ es → G.incVertex e2 (vs.get i2) →
        (P₂.extVert = none ∧ P₂.edges = [e2] ∨ ∃ u2, P₂.extVert = some u2 ∧ u2 ∉ vs ∧ G.joins e2 (vs.get i2) u2) →
        i1 ≠ i2 := by
      intro i1 e1 he1_n hinc1 hcase1 i2 e2 he2_n hinc2 hcase2 heq_i
      subst heq_i
      have hle1 := cycle_vertex_at_most_one_off_edge hcubic hcyc.1 (vs.get i1) (List.get_mem _ _)
      have hm1 : e1 ∈ G.incEdges (vs.get i1) \ es.toFinset :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc1⟩, by simpa using he1_n⟩
      have hm2 : e2 ∈ G.incEdges (vs.get i1) \ es.toFinset :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc2⟩, by simpa using he2_n⟩
      have he12 : e1 = e2 := Finset.card_le_one.mp hle1 e1 hm1 e2 hm2
      subst he12
      rcases hcase1 with ⟨hopt1, hed1⟩ | ⟨u1, hopt1, hu1_nC, hjo1⟩ <;>
      rcases hcase2 with ⟨hopt2, hed2⟩ | ⟨u2, hopt2, hu2_nC, hjo2⟩
      · exact hdiff (by rw [hed1, hed2])
      · have hs1 := P₁.hspec; rw [hopt1] at hs1
        obtain ⟨e', hed1', _, hjo1'⟩ := hs1
        have heq_e : e' = e1 := (List.cons.inj (hed1'.symm.trans hed1)).1
        rw [heq_e] at hjo1'
        have h1 : G.u e1 ∈ vs ∧ G.v e1 ∈ vs := by
          rcases hjo1' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by rw [h1]; exact List.get_mem _ _, by rw [h2]; exact List.get_mem _ _⟩
        rcases hjo2 with ⟨_, hv⟩ | ⟨hu, _⟩
        · exact hu2_nC (hv ▸ h1.2)
        · exact hu2_nC (hu ▸ h1.1)
      · have hs2 := P₂.hspec; rw [hopt2] at hs2
        obtain ⟨e', hed2', _, hjo2'⟩ := hs2
        have heq_e : e' = e1 := (List.cons.inj (hed2'.symm.trans hed2)).1
        rw [heq_e] at hjo2'
        have h2 : G.u e1 ∈ vs ∧ G.v e1 ∈ vs := by
          rcases hjo2' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by rw [h1]; exact List.get_mem _ _, by rw [h2]; exact List.get_mem _ _⟩
        rcases hjo1 with ⟨_, hv⟩ | ⟨hu, _⟩
        · exact hu1_nC (hv ▸ h2.2)
        · exact hu1_nC (hu ▸ h2.1)
      · have hu12 : u1 = u2 :=
          ((joins_iff_inc_other.mp hjo1).2.symm).trans (joins_iff_inc_other.mp hjo2).2
        exact hnot_same_u u1 hopt1 (hu12 ▸ hopt2)
    have hget_end : ∀ (P : ShortExtPath G W vs es),
        (∃ e, e ∉ es ∧ G.incVertex e (vs.get P.ia) ∧
          (P.extVert = none ∧ P.edges = [e] ∨ ∃ u, P.extVert = some u ∧ u ∉ vs ∧ G.joins e (vs.get P.ia) u)) ∧
        (∃ e, e ∉ es ∧ G.incVertex e (vs.get P.ib) ∧
          (P.extVert = none ∧ P.edges = [e] ∨ ∃ u, P.extVert = some u ∧ u ∉ vs ∧ G.joins e (vs.get P.ib) u)) := by
      intro P
      cases hopt : P.extVert with
      | none =>
          have hs := P.hspec; rw [hopt] at hs; obtain ⟨e, hed, hen, hjo⟩ := hs
          exact ⟨⟨e, hen, (joins_iff_inc_other.mp hjo).1, Or.inl ⟨rfl, hed⟩⟩,
            ⟨e, hen, (joins_iff_inc_other.mp (joins_symm.mp hjo)).1, Or.inl ⟨rfl, hed⟩⟩⟩
      | some u =>
          have hs := P.hspec; rw [hopt] at hs; obtain ⟨e1, e2, _, _, _, hu_nC, hj1, hj2⟩ := hs
          have hnot_es : ∀ f a, G.joins f a u → f ∉ es := fun f a hj hf => by
            obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hf
            have hcj := hcyc.1.2.2.2.2 idx.val (by omega) idx.isLt; rw [hidx] at hcj
            have hboth : G.u f ∈ vs ∧ G.v f ∈ vs := by
              rcases hcj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by rw [h1]; exact List.get_mem _ _, by rw [h2]; exact List.get_mem _ _⟩
            rcases hj with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact hu_nC (h2 ▸ hboth.2); exact hu_nC (h1 ▸ hboth.1)]
          exact ⟨⟨e1, hnot_es e1 _ hj1, (joins_iff_inc_other.mp hj1).1, Or.inr ⟨u, rfl, hu_nC, hj1⟩⟩,
            ⟨e2, hnot_es e2 _ (joins_symm.mp hj2), (joins_iff_inc_other.mp (joins_symm.mp hj2)).1,
              Or.inr ⟨u, rfl, hu_nC, joins_symm.mp hj2⟩⟩⟩
    obtain ⟨⟨e1a, h1an, h1ai, h1ac⟩, ⟨e1b, h1bn, h1bi, h1bc⟩⟩ := hget_end P₁
    obtain ⟨⟨e2a, h2an, h2ai, h2ac⟩, ⟨e2b, h2bn, h2bi, h2bc⟩⟩ := hget_end P₂
    exact ⟨hno_share P₁.ia e1a h1an h1ai h1ac P₂.ia e2a h2an h2ai h2ac,
      hno_share P₁.ia e1a h1an h1ai h1ac P₂.ib e2b h2bn h2bi h2bc,
      hno_share P₁.ib e1b h1bn h1bi h1bc P₂.ia e2a h2an h2ai h2ac,
      hno_share P₁.ib e1b h1bn h1bi h1bc P₂.ib e2b h2bn h2bi h2bc⟩
  have h1a_lt : P₁.ia.val < L := hvl ▸ P₁.ia.isLt
  have h1b_lt : P₁.ib.val < L := hvl ▸ P₁.ib.isLt
  have h2a_lt : P₂.ia.val < L := hvl ▸ P₂.ia.isLt
  have h2b_lt : P₂.ib.val < L := hvl ▸ P₂.ib.isLt
  let o1b := (P₁.ib.val + L - P₁.ia.val) % L
  let o2a := (P₂.ia.val + L - P₁.ia.val) % L
  let o2b := (P₂.ib.val + L - P₁.ia.val) % L
  have ho1b_ite : o1b = if P₁.ia.val ≤ P₁.ib.val then P₁.ib.val - P₁.ia.val else P₁.ib.val + L - P₁.ia.val :=
    mod_sub_eq_ite h1a_lt h1b_lt
  have ho2a_ite : o2a = if P₁.ia.val ≤ P₂.ia.val then P₂.ia.val - P₁.ia.val else P₂.ia.val + L - P₁.ia.val :=
    mod_sub_eq_ite h1a_lt h2a_lt
  have ho2b_ite : o2b = if P₁.ia.val ≤ P₂.ib.val then P₂.ib.val - P₁.ia.val else P₂.ib.val + L - P₁.ia.val :=
    mod_sub_eq_ite h1a_lt h2b_lt
  have hdistinct_o : 1 ≤ o1b ∧ 1 ≤ o2a ∧ 1 ≤ o2b ∧ o1b < L ∧ o2a < L ∧ o2b < L ∧
      o1b ≠ o2a ∧ o1b ≠ o2b ∧ o2a ≠ o2b := by
    have hn1 := Fin.val_ne_of_ne P₁.hne; have hn2 := Fin.val_ne_of_ne P₂.hne
    have hn3 := Fin.val_ne_of_ne hends_disj.1; have hn4 := Fin.val_ne_of_ne hends_disj.2.1
    have hn5 := Fin.val_ne_of_ne hends_disj.2.2.1; have hn6 := Fin.val_ne_of_ne hends_disj.2.2.2
    rw [ho1b_ite, ho2a_ite, ho2b_ite]; split_ifs <;> omega
  let q2a := if o2a < o2b then P₂.ia else P₂.ib
  let q2b := if o2a < o2b then P₂.ib else P₂.ia
  have hq2a_lt : q2a.val < L := hvl ▸ q2a.isLt
  have hq2b_lt : q2b.val < L := hvl ▸ q2b.isLt
  let oA := (q2a.val + L - P₁.ia.val) % L
  let oB := (q2b.val + L - P₁.ia.val) % L
  have hoAB : 1 ≤ oA ∧ oA < oB ∧ oB < L ∧ o1b ≠ oA ∧ o1b ≠ oB := by
    dsimp only [oA, oB, q2a, q2b]; split_ifs <;> omega
  have hQ2_or : (P₂.ia = q2a ∧ P₂.ib = q2b) ∨ (P₂.ia = q2b ∧ P₂.ib = q2a) := by
    dsimp only [q2a, q2b]; split_ifs <;> simp
  have hP1_len_le2 : P₁.edges.length ≤ 2 := by
    cases h : P₁.extVert with
    | none => have hs := P₁.hspec; rw [h] at hs; rcases hs with ⟨_, h1, _⟩; simp [h1]
    | some _ => have hs := P₁.hspec; rw [h] at hs; rcases hs with ⟨_, _, h1, _⟩; simp [h1]
  have hP2_len_le2 : P₂.edges.length ≤ 2 := by
    cases h : P₂.extVert with
    | none => have hs := P₂.hspec; rw [h] at hs; rcases hs with ⟨_, h1, _⟩; simp [h1]
    | some _ => have hs := P₂.hspec; rw [h] at hs; rcases hs with ⟨_, _, h1, _⟩; simp [h1]
  have hpar_o1 : (P₁.edges.length + o1b) % 2 = 1 := by
    rcases hL_even with ⟨half, hhalf⟩; rcases hP1_par.1 with ⟨k, hk⟩
    rw [ho1b_ite]; split_ifs <;> omega
  have hpar_o2 : (P₂.edges.length + (oB - oA)) % 2 = 1 := by
    rcases hL_even with ⟨half, hhalf⟩; rcases hP2_par.1 with ⟨k, hk⟩
    have hoA_eq : oA = if o2a < o2b then o2a else o2b := by dsimp only [oA, q2a]; split_ifs <;> rfl
    have hoB_eq : oB = if o2a < o2b then o2b else o2a := by dsimp only [oB, q2b]; split_ifs <;> rfl
    rw [hoA_eq, hoB_eq]; split_ifs <;> rw [ho2a_ite, ho2b_ite] at * <;> split_ifs at * <;> omega
  have hoA_def : (q2a.val + es.length - P₁.ia.val) % es.length = oA := rfl
  have hoB_def : (q2b.val + es.length - P₁.ia.val) % es.length = oB := rfl
  have ho1b_def : (P₁.ib.val + es.length - P₁.ia.val) % es.length = o1b := rfl
  -- Case 1: **Interlacing** (`oA < o1b < oB`)!
  by_cases hinter : oA < o1b ∧ o1b < oB
  · by_cases hch1 : oA + (oB - o1b) ≤ L / 2
    · -- Choice 1: Arc 1 = `P₁.ia → q2a` (len `oA`), Arc 2 reversed = `q2b → P₁.ib` (len `oB - o1b`),
      -- `Q1 = P₂` (`q2a ↔ q2b`), `Q2 = P₁` (`P₁.ib ↔ P₁.ia`)!
      refine two_arc_short_cycle_contradiction hcyc hvsW hshort true
        P₁.ia q2a P₁.ib q2b P₂ P₁ (by rw [hoA_def]; omega) (by rw [hoA_def, ho1b_def]; omega)
        (by rw [ho1b_def, hoB_def]; omega) (by rw [hoB_def]; omega) ?_ ?_
        (fun u1 u2 h1 h2 => (hdisj_ext u2 u1 h2 h1).symm) ?_ ?_
      · simp only [↓reduceIte]; exact hQ2_or
      · simp
      · rw [hoA_def, hoB_def, ho1b_def]; exact Nat.even_iff.mpr (by omega)
      · rw [hoA_def, hoB_def, ho1b_def]; rcases hL_even with ⟨half, hhalf⟩; omega
    · -- Choice 2: Arc 1 = `q2a → P₁.ib` (len `o1b - oA`), Arc 2 reversed = `P₁.ia → q2b` (len `L - oB`),
      -- `Q1 = P₁` (`P₁.ib ↔ P₁.ia`), `Q2 = P₂` (`q2b ↔ q2a`)!
      have h_ot1 : (P₁.ib.val + es.length - q2a.val) % es.length = o1b - oA := by
        have h := mod_sub_of_offsets h1a_lt hq2a_lt h1b_lt
        change (P₁.ib.val + es.length - q2a.val) % es.length = if oA ≤ o1b then o1b - oA else o1b + L - oA at h
        rw [h]; split_ifs <;> omega
      have h_os2 : (q2b.val + es.length - q2a.val) % es.length = oB - oA := by
        have h := mod_sub_of_offsets h1a_lt hq2a_lt hq2b_lt
        change (q2b.val + es.length - q2a.val) % es.length = if oA ≤ oB then oB - oA else oB + L - oA at h
        rw [h]; split_ifs <;> omega
      have h_ot2 : (P₁.ia.val + es.length - q2a.val) % es.length = L - oA := by
        have h := mod_sub_of_offsets h1a_lt hq2a_lt h1a_lt
        have hz : (P₁.ia.val + L - P₁.ia.val) % L = 0 := by rw [mod_sub_eq_ite h1a_lt h1a_lt]; simp
        change (P₁.ia.val + es.length - q2a.val) % es.length = if oA ≤ (P₁.ia.val + L - P₁.ia.val) % L then _ else _ at h
        rw [h, hz]; split_ifs <;> omega
      refine two_arc_short_cycle_contradiction hcyc hvsW hshort true
        q2a P₁.ib q2b P₁.ia P₁ P₂ (by rw [h_ot1]; omega) (by rw [h_ot1, h_os2]; omega)
        (by rw [h_os2, h_ot2]; omega) (by rw [h_ot2]; omega) ?_ ?_ hdisj_ext ?_ ?_
      · simp
      · simp only [↓reduceIte]; exact hQ2_or.symm
      · rw [h_ot1, h_os2, h_ot2]; rcases hL_even with ⟨half, hhalf⟩; exact Nat.even_iff.mpr (by omega)
      · rw [h_ot1, h_os2, h_ot2]; rcases hL_even with ⟨half, hhalf⟩; omega
  · -- Case 2: **Non-interlacing** (`o1b < oA` OR `oB < o1b`)!
    have hlen2 : P₂.edges.length < oB - oA := by
      have h2a : P₂.edges.length < (P₂.ib.val + L - P₂.ia.val) % L := hP2_par.2.1
      have h2b : P₂.edges.length < (P₂.ia.val + L - P₂.ib.val) % L := hP2_par.2.2
      have hsub1 := mod_sub_of_offsets h1a_lt h2a_lt h2b_lt
      have hsub2 := mod_sub_of_offsets h1a_lt h2b_lt h2a_lt
      change (P₂.ib.val + L - P₂.ia.val) % L = if o2a ≤ o2b then o2b - o2a else o2b + L - o2a at hsub1
      change (P₂.ia.val + L - P₂.ib.val) % L = if o2b ≤ o2a then o2a - o2b else o2a + L - o2b at hsub2
      have hoA_eq : oA = if o2a < o2b then o2a else o2b := by dsimp only [oA, q2a]; split_ifs <;> rfl
      have hoB_eq : oB = if o2a < o2b then o2b else o2a := by dsimp only [oB, q2b]; split_ifs <;> rfl
      rw [hoA_eq, hoB_eq]; rw [hsub1] at h2a; rw [hsub2] at h2b
      split_ifs at h2a h2b ⊢ <;> omega
    rcases (show o1b < oA ∨ oB < o1b by omega) with h_before | h_inside
    · have h_ot1 : (q2a.val + es.length - P₁.ib.val) % es.length = oA - o1b := by
        have h := mod_sub_of_offsets h1a_lt h1b_lt hq2a_lt
        change (q2a.val + es.length - P₁.ib.val) % es.length = if o1b ≤ oA then oA - o1b else oA + L - o1b at h
        rw [h]; split_ifs <;> omega
      have h_os2 : (q2b.val + es.length - P₁.ib.val) % es.length = oB - o1b := by
        have h := mod_sub_of_offsets h1a_lt h1b_lt hq2b_lt
        change (q2b.val + es.length - P₁.ib.val) % es.length = if o1b ≤ oB then oB - o1b else oB + L - o1b at h
        rw [h]; split_ifs <;> omega
      have h_ot2 : (P₁.ia.val + es.length - P₁.ib.val) % es.length = L - o1b := by
        have h := mod_sub_of_offsets h1a_lt h1b_lt h1a_lt
        have hz : (P₁.ia.val + L - P₁.ia.val) % L = 0 := by rw [mod_sub_eq_ite h1a_lt h1a_lt]; simp
        change (P₁.ia.val + es.length - P₁.ib.val) % es.length = if o1b ≤ (P₁.ia.val + L - P₁.ia.val) % L then _ else _ at h
        rw [h, hz]; split_ifs <;> omega
      have hlen1 : P₁.edges.length < o1b := hP1_par.2.1
      refine two_arc_short_cycle_contradiction hcyc hvsW hshort false
        P₁.ib q2a q2b P₁.ia P₂ P₁ (by rw [h_ot1]; omega) (by rw [h_ot1, h_os2]; omega)
        (by rw [h_os2, h_ot2]; omega) (by rw [h_ot2]; omega) ?_ ?_
        (fun u1 u2 h1 h2 => (hdisj_ext u2 u1 h2 h1).symm) ?_ ?_
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hQ2_or
      · simp
      · rw [h_ot1, h_os2, h_ot2]; rcases hL_even with ⟨half, hhalf⟩; exact Nat.even_iff.mpr (by omega)
      · rw [h_ot1, h_os2, h_ot2]; omega
    · have hlen1 : P₁.edges.length < L - o1b := by
        have h : P₁.edges.length < (P₁.ia.val + L - P₁.ib.val) % L := hP1_par.2.2
        have hsub := mod_sub_of_offsets h1a_lt h1b_lt h1a_lt
        have hz : (P₁.ia.val + L - P₁.ia.val) % L = 0 := by rw [mod_sub_eq_ite h1a_lt h1a_lt]; simp
        change (P₁.ia.val + L - P₁.ib.val) % L = if o1b ≤ (P₁.ia.val + L - P₁.ia.val) % L then _ else _ at hsub
        rw [hsub, hz] at h; split_ifs at h <;> omega
      refine two_arc_short_cycle_contradiction hcyc hvsW hshort false
        P₁.ia q2a q2b P₁.ib P₂ P₁ (by rw [hoA_def]; omega) (by rw [hoA_def, hoB_def]; omega)
        (by rw [hoB_def, ho1b_def]; omega) (by rw [ho1b_def]; omega) ?_ ?_
        (fun u1 u2 h1 h2 => (hdisj_ext u2 u1 h2 h1).symm) ?_ ?_
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hQ2_or
      · simp
      · rw [hoA_def, hoB_def, ho1b_def]; exact Nat.even_iff.mpr (by omega)
      · rw [hoA_def, hoB_def, ho1b_def]; omega

end ChordsAndEars

/-! ## Section 4: Pairwise-Disjoint Odd Fundamental Cycles & Lemma 3 (`lem:one`) -/

section LemmaOneExterior

variable {n m : ℕ}

private def fin3Fun {α : Type*} (a b c : α) : Fin 3 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

private lemma bfsTree_edges_cast {G : Multigraph n m} {B₁ B₂ : Finset (Fin n)} {x : Fin n} {r : ℕ}
    (h : B₁ = B₂) (T : BFSTree G B₁ x r) :
    (h ▸ T : BFSTree G B₂ x r).edges = T.edges := by
  subst h; rfl

/-- Every vertex `w` on a simple cycle `(vs, es)` of length `≥ 3` in `U` has EXACTLY TWO incident
edges in `es.toFinset`, and every edge of `es` lies in `G.internalEdges U`. -/
lemma cycle_vertex_incEdges_card_two {G : Multigraph n m} {U : Finset (Fin n)}
    {vs : List (Fin n)} {es : List (Fin m)}
    (hcyc : G.IsSimpleCycle vs es) (hge3 : 3 ≤ es.length)
    (hvsU : ∀ v ∈ vs, v ∈ U) {w : Fin n} (hw : w ∈ vs) :
    (es.toFinset ∩ G.incEdges w).card = 2 ∧ es.toFinset ⊆ G.internalEdges U := by
  classical
  have hsub_int : es.toFinset ⊆ G.internalEdges U := by
    intro f hf
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hf)
    have hvl : vs.length = es.length := hcyc.2.1.symm
    have hjk := hcyc.2.2.2.2 k.val (by rw [hvl]; exact k.isLt) k.isLt
    rw [hk] at hjk
    have h1 := hvsU _ (List.get_mem vs ⟨k.val, by rw [hvl]; exact k.isLt⟩)
    have h2 := hvsU _ (List.get_mem vs ⟨(k.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hjk with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨hu.symm ▸ h1, hv.symm ▸ h2⟩
    · exact ⟨hu.symm ▸ h2, hv.symm ▸ h1⟩
  obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hw
  let L := es.length
  have hvl : vs.length = L := hcyc.2.1.symm
  have hi_lt : idx.val < L := by rw [← hvl]; exact idx.isLt
  let p_idx : ℕ := (idx.val + L - 1) % L
  have hp_lt : p_idx < L := Nat.mod_lt _ (by omega)
  have hp_val : p_idx = if idx.val = 0 then L - 1 else idx.val - 1 := by
    dsimp only [p_idx]; split_ifs with h0
    · rw [h0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
    · rw [show idx.val + L - 1 = (idx.val - 1) + L by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  let f1 := es.get ⟨idx.val, hi_lt⟩
  let f2 := es.get ⟨p_idx, hp_lt⟩
  have hf12 : f1 ≠ f2 := fun heq => by
    have hinj := congrArg Fin.val (List.nodup_iff_injective_get.mp hcyc.2.2.2.1 heq)
    dsimp only at hinj; split_ifs at hp_val <;> omega
  have heq_set : es.toFinset ∩ G.incEdges w = {f1, f2} := by
    apply Finset.Subset.antisymm
    · intro f hf
      have hinc := (Finset.mem_filter.mp (Finset.mem_inter.mp hf).2).2
      obtain ⟨k, hk⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp (Finset.mem_inter.mp hf).1)
      have hj := hcyc.2.2.2.2 k.val (by rw [hvl]; exact k.isLt) k.isLt; rw [hk] at hj
      have hv_or : vs.get ⟨k.val, by rw [hvl]; exact k.isLt⟩ = w ∨
          vs.get ⟨(k.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩ = w := by
        rcases hj with ⟨hu, hv'⟩ | ⟨hu, hv'⟩ <;> rcases hinc with h | h
        · exact Or.inl (hu.symm.trans h)
        · exact Or.inr (hv'.symm.trans h)
        · exact Or.inr (hu.symm.trans h)
        · exact Or.inl (hv'.symm.trans h)
      rw [← hidx] at hv_or
      rcases hv_or with heq | heq
      · have hk_eq : k.val = idx.val := congrArg Fin.val (List.nodup_iff_injective_get.mp hcyc.2.2.1 heq)
        have hke : k = ⟨idx.val, hi_lt⟩ := Fin.ext hk_eq
        rw [← hk, hke]; exact Finset.mem_insert_self _ _
      · have hk_eq := congrArg Fin.val (List.nodup_iff_injective_get.mp hcyc.2.2.1 heq)
        dsimp only at hk_eq
        have hmod' : (k.val + 1) % L = idx.val := by simpa only [hvl] using hk_eq
        have hkp : k.val = p_idx := by
          have h1 := mod_add_eq_ite k.isLt (by omega : 1 < L)
          rw [h1] at hmod'
          dsimp only [p_idx]
          split_ifs at hmod'
          · rw [show idx.val + L - 1 = k.val + L by omega, Nat.add_mod_right]
            exact (Nat.mod_eq_of_lt k.isLt).symm
          · rw [show idx.val + L - 1 = L - 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega
        have hke : k = ⟨p_idx, hp_lt⟩ := Fin.ext hkp
        rw [← hk, hke]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hf2
      · have hj := hcyc.2.2.2.2 idx.val (by omega) hi_lt; rw [hidx] at hj
        exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.get_mem _ _),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (joins_iff_inc_other.mp hj).1⟩⟩
      · rw [Finset.mem_singleton.mp hf2]
        have hj := hcyc.2.2.2.2 p_idx (by omega) hp_lt
        have hmod : (p_idx + 1) % vs.length = idx.val := by
          have h' : (p_idx + 1) % L = idx.val := by
            rw [hp_val]; split_ifs with h0
            · rw [show L - 1 + 1 = L by omega, Nat.mod_self, h0]
            · rw [show idx.val - 1 + 1 = idx.val by omega]; exact Nat.mod_eq_of_lt hi_lt
          rwa [← hvl] at h'
        have hget : vs.get ⟨(p_idx + 1) % vs.length, Nat.mod_lt _ (by omega)⟩ = w := by
          rw [← hidx]; congr 1; exact Fin.ext hmod
        rw [hget] at hj
        exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.get_mem _ _),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (joins_iff_inc_other.mp (joins_symm.mp hj)).1⟩⟩
  exact ⟨by rw [heq_set, Finset.card_pair hf12], hsub_int⟩

/-- Every edge `f ∈ T.edges` of a BFS tree joins some vertex `c ∈ U \ {x}` to its unique parent `T.parentV c`. -/
lemma bfsTree_edge_parent_dichotomy {G : Multigraph n m} {U : Finset (Fin n)} {x : Fin n} {r : ℕ}
    (T : BFSTree G U x r) {f : Fin m} (hf : f ∈ T.edges) {a b : Fin n} (hjo : G.joins f a b) :
    (a ≠ x ∧ a ∈ U ∧ T.parentV a = b ∧ T.parentE a = some f ∧ T.dist a = T.dist b + 1) ∨
    (b ≠ x ∧ b ∈ U ∧ T.parentV b = a ∧ T.parentE b = some f ∧ T.dist b = T.dist a + 1) := by
  obtain ⟨v, hvU, hvx, hpe⟩ := T.hedges_eq f hf
  obtain ⟨e', _, hpe', _, hd, hjo'⟩ := T.hparent v hvU hvx
  have hee' : e' = f := Option.some.inj (hpe'.symm.trans hpe)
  subst hee'
  rcases hjo with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases hjo' with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
  · have hav : a = v := hu1.symm.trans hu2; have hbp : b = T.parentV v := hv1.symm.trans hv2
    subst hav; subst hbp; exact Or.inl ⟨hvx, hvU, rfl, hpe, hd.symm⟩
  · have hap : a = T.parentV v := hu1.symm.trans hu2; have hbv : b = v := hv1.symm.trans hv2
    subst hap; subst hbv; exact Or.inr ⟨hvx, hvU, rfl, hpe, hd.symm⟩
  · have hbv : b = v := hu1.symm.trans hu2; have hap : a = T.parentV v := hv1.symm.trans hv2
    subst hbv; subst hap; exact Or.inr ⟨hvx, hvU, rfl, hpe, hd.symm⟩
  · have hbp : b = T.parentV v := hu1.symm.trans hu2; have hav : a = v := hv1.symm.trans hv2
    subst hbp; subst hav; exact Or.inl ⟨hvx, hvU, rfl, hpe, hd.symm⟩

/-- **Pairwise-Disjoint Odd Fundamental Cycles** (reusable for BOTH Lemma 3 `lem:one` and `ℓ = 8`!):
If `T` is a spanning `BFSTree` of `U = G.bfsBall ∅ U r {x}` where `G[U]` is subcubic, simple,
triangle-free, and has NO simple even cycle at all (`HasNoShortEvenCycleOn G U U.card`):
1. Every nontree edge `e ∈ nonTree := G.internalEdges U \ T.edges` has a simple odd fundamental cycle
   `(vsF e he, esF e he)` in `G[U]` of length `≥ 5`, with `esF e he` ending in `e` and all other edges in `T.edges`;
2. Distinct nontree edges `e₁ ≠ e₂` have pairwise vertex-disjoint fundamental cycles;
3. Each fundamental cycle has a unique minimum-`T.dist` vertex `lca e he ∈ vsF e he` such that every
   `v ∈ vsF e he` with `v ≠ lca e he` has `T.dist (lca e he) < T.dist v`, `v ≠ x`, `T.parentV v ∈ vsF e he`,
   and `∃ fp, T.parentE v = some fp ∧ fp ∈ esF e he`;
4. `5 * nonTree.card ≤ U.card` and `(G.internalEdges U).card = (U.card - 1) + nonTree.card`! -/
theorem bfsTree_fundamental_cycles_odd_disjoint {G : Multigraph n m}
    {U : Finset (Fin n)} {x : Fin n} {r : ℕ}
    (hball : G.bfsBall ∅ U r {x} = U)
    (T : BFSTree G U x r)
    (hsub3 : ∀ v ∈ U, (G.incEdges v ∩ G.internalEdges U).card ≤ 3)
    (hsimp : IsSimpleTriangleFreeOn G U)
    (hnoEven : HasNoShortEvenCycleOn G U U.card) :
    let nonTree := G.internalEdges U \ T.edges
    ∃ (vsF : ∀ e ∈ nonTree, List (Fin n)) (esF : ∀ e ∈ nonTree, List (Fin m))
      (lca : ∀ e ∈ nonTree, Fin n),
      (∀ (e : Fin m) (he : e ∈ nonTree),
        G.IsSimpleCycle (vsF e he) (esF e he) ∧
        Odd (esF e he).length ∧ 5 ≤ (esF e he).length ∧
        (∀ v ∈ vsF e he, v ∈ U) ∧
        e ∈ esF e he ∧
        (∀ f ∈ esF e he, f = e ∨ f ∈ T.edges) ∧
        lca e he ∈ vsF e he ∧
        (∀ v ∈ vsF e he, v ≠ lca e he →
          T.dist (lca e he) < T.dist v ∧ v ≠ x ∧ T.parentV v ∈ vsF e he ∧
          ∃ fp, T.parentE v = some fp ∧ fp ∈ esF e he)) ∧
      (∀ (e₁ : Fin m) (he₁ : e₁ ∈ nonTree) (e₂ : Fin m) (he₂ : e₂ ∈ nonTree),
        e₁ ≠ e₂ → Disjoint (vsF e₁ he₁).toFinset (vsF e₂ he₂).toFinset) ∧
      5 * nonTree.card ≤ U.card ∧
      (G.internalEdges U).card = (U.card - 1) + nonTree.card := by
  classical
  intro nonTree
  let hTball : BFSTree G (G.bfsBall ∅ U r {x}) x r := hball.symm ▸ T
  have hT_eq : hTball.edges = T.edges := bfsTree_edges_cast hball.symm T
  -- Helper: any simple cycle in `U` has length `≤ U.card`, so `hnoEven` forbids ALL simple even cycles in `U`!
  have hnoEven_all : ∀ (vs : List (Fin n)) (es : List (Fin m)),
      (∀ v ∈ vs, v ∈ U) → G.IsSimpleEvenCycle vs es → False := by
    intro vs es hvU hcy
    have hle : vs.length ≤ U.card := by
      rw [← List.toFinset_card_of_nodup hcy.1.2.2.1]
      exact Finset.card_le_card fun v hv => hvU v (List.mem_toFinset.mp hv)
    have hgt := hnoEven vs es hvU hcy
    have := hcy.1.2.1; omega
  -- Extract fundamental cycles from `BFSTree.fundamentalCycle_exists`:
  have hfund : ∀ e ∈ nonTree, ∃ (vs : List (Fin n)) (es : List (Fin m)),
      G.IsSimpleCycle vs es ∧ 3 ≤ es.length ∧ (∀ v ∈ vs, v ∈ U) ∧
      e ∈ es ∧ (∀ f ∈ es, f = e ∨ f ∈ T.edges) ∧ es.getLast? = some e := by
    intro e he
    have heB : e ∈ G.internalEdges (G.bfsBall ∅ U r {x}) := hball.symm ▸ (Finset.mem_sdiff.mp he).1
    have heT : e ∉ hTball.edges := by rw [hT_eq]; exact (Finset.mem_sdiff.mp he).2
    obtain ⟨vs, es, hcyc, hge3, hvB, _, hemem, hsubT, _, _, _, _, _, hes_eq, _, _, _, _⟩ :=
      hTball.fundamentalCycle_exists hsimp (by rw [hball]) e heB heT
    refine ⟨vs, es, hcyc, hge3, fun v hv => hball ▸ hvB v hv, hemem,
      fun f hf => by simpa only [hT_eq] using hsubT f hf, ?_⟩
    rw [hes_eq]; simp
  choose vsF esF hF_cyc hF_ge3 hF_inU hF_mem hF_subT hF_last using hfund
  have hF_last_get : ∀ (e : Fin m) (he : e ∈ nonTree),
      (esF e he).get ⟨(esF e he).length - 1, by have := hF_ge3 e he; omega⟩ = e := by
    intro e he
    have hgl := hF_last e he
    have hpos : 0 < (esF e he).length := by have := hF_ge3 e he; omega
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hgl
    exact Option.some.inj hgl
  -- Every fundamental cycle has ODD length `≥ 5`!
  have hF_odd_ge5 : ∀ (e : Fin m) (he : e ∈ nonTree),
      Odd (esF e he).length ∧ 5 ≤ (esF e he).length := by
    intro e he
    have hcyc := hF_cyc e he; have hge3 := hF_ge3 e he
    have hvl_eq : (vsF e he).length = (esF e he).length := hcyc.2.1.symm
    have hnot_even : ¬ Even (esF e he).length := fun hev => by
      have hge4 : 4 ≤ (vsF e he).length := by rcases hev with ⟨k, hk⟩; omega
      exact hnoEven_all (vsF e he) (esF e he) (hF_inU e he) ⟨hcyc, hge4, by rwa [hvl_eq]⟩
    have hodd : Odd (esF e he).length := Nat.not_even_iff_odd.mp hnot_even
    have hne3 : (esF e he).length ≠ 3 := by
      intro h3
      have hvl : (vsF e he).length = 3 := by omega
      let a := (vsF e he).get ⟨0, by omega⟩
      let b := (vsF e he).get ⟨1, by omega⟩
      let c := (vsF e he).get ⟨2, by omega⟩
      have hab : a ≠ b := fun h => by
        have := congrArg Fin.val (List.nodup_iff_injective_get.mp hcyc.2.2.1 h); dsimp only at this; omega
      have hbc : b ≠ c := fun h => by
        have := congrArg Fin.val (List.nodup_iff_injective_get.mp hcyc.2.2.1 h); dsimp only at this; omega
      have hac : a ≠ c := fun h => by
        have := congrArg Fin.val (List.nodup_iff_injective_get.mp hcyc.2.2.1 h); dsimp only at this; omega
      have hinU : ∀ (k : ℕ) (hk : k < (esF e he).length), (esF e he).get ⟨k, hk⟩ ∈ G.internalEdges U := by
        intro k hk
        exact (cycle_vertex_incEdges_card_two hcyc hge3 (hF_inU e he) (List.get_mem (vsF e he) ⟨0, by omega⟩)).2
          (List.mem_toFinset.mpr (List.get_mem _ _))
      have hm0 : (0 + 1) % (vsF e he).length = 1 := by rw [hvl]
      have hm1 : (1 + 1) % (vsF e he).length = 2 := by rw [hvl]
      have hm2 : (2 + 1) % (vsF e he).length = 0 := by rw [hvl]
      have hj0 : G.joins ((esF e he).get ⟨0, by omega⟩) a b := by
        have h := hcyc.2.2.2.2 0 (by omega) (by omega)
        rw [show (⟨(0 + 1) % (vsF e he).length, Nat.mod_lt _ (by omega)⟩ : Fin (vsF e he).length) =
          ⟨1, by omega⟩ from Fin.ext hm0] at h
        exact h
      have hj1 : G.joins ((esF e he).get ⟨1, by omega⟩) b c := by
        have h := hcyc.2.2.2.2 1 (by omega) (by omega)
        rw [show (⟨(1 + 1) % (vsF e he).length, Nat.mod_lt _ (by omega)⟩ : Fin (vsF e he).length) =
          ⟨2, by omega⟩ from Fin.ext hm1] at h
        exact h
      have hj2 : G.joins ((esF e he).get ⟨2, by omega⟩) c a := by
        have h := hcyc.2.2.2.2 2 (by omega) (by omega)
        rw [show (⟨(2 + 1) % (vsF e he).length, Nat.mod_lt _ (by omega)⟩ : Fin (vsF e he).length) =
          ⟨0, by omega⟩ from Fin.ext hm2] at h
        exact h
      exact hsimp.2 _ (hinU 0 (by omega)) _ (hinU 1 (by omega)) _ (hinU 2 (by omega))
        a b c hab hbc hac hj0 hj1 hj2
    rcases hodd with ⟨k, hk⟩; exact ⟨⟨k, hk⟩, by omega⟩
  -- Helper: split `esF e he = es_path ++ [e]` with `es_path ⊆ T.edges`:
  have hF_split : ∀ (e : Fin m) (he : e ∈ nonTree),
      let esp := (esF e he).take ((esF e he).length - 1)
      esF e he = esp ++ [e] ∧ esp.length = (esF e he).length - 1 ∧
      (∀ f ∈ esp, f ∈ T.edges) ∧ esp.Nodup ∧
      (∀ i (hi : i < esp.length), G.joins (esp.get ⟨i, hi⟩)
        ((vsF e he).get ⟨i, by simp [esp] at hi; have := (hF_cyc e he).2.1; have := (hF_odd_ge5 e he).2; omega⟩)
        ((vsF e he).get ⟨i + 1, by simp [esp] at hi; have := (hF_cyc e he).2.1; have := (hF_odd_ge5 e he).2; omega⟩)) := by
    intro e he esp
    have hcyc := hF_cyc e he; have hge5 := (hF_odd_ge5 e he).2
    have hsplit : esF e he = esp ++ [e] := by
      have h := List.take_append_drop ((esF e he).length - 1) (esF e he)
      have hdrop : (esF e he).drop ((esF e he).length - 1) = [e] := by
        have hlen_d : ((esF e he).drop ((esF e he).length - 1)).length = 1 := by simp; omega
        cases hd : (esF e he).drop ((esF e he).length - 1) with
        | nil => simp [hd] at hlen_d
        | cons a as =>
          cases as with
          | nil =>
            have ha : a = (esF e he).get ⟨(esF e he).length - 1, by omega⟩ := by
              have hget := congrArg (fun l => l[0]?) hd
              simp only [List.getElem?_drop, add_zero, List.getElem?_cons_zero] at hget
              rw [List.getElem?_eq_getElem (by omega)] at hget
              exact (Option.some.inj hget).symm
            rw [ha, hF_last_get e he]
          | cons _ _ => simp [hd] at hlen_d
      rw [hdrop] at h; exact h.symm
    have hlen : esp.length = (esF e he).length - 1 := by simp [esp]
    have hnd : esp.Nodup := by
      have h := hcyc.2.2.2.1; rw [hsplit, List.nodup_append] at h; exact h.1
    have hsubT : ∀ f ∈ esp, f ∈ T.edges := fun f hf => by
      have hfa : f ∈ esF e he := by rw [hsplit]; exact List.mem_append_left _ hf
      rcases hF_subT e he f hfa with rfl | hT
      · have h := hcyc.2.2.2.1; rw [hsplit, List.nodup_append] at h
        exact absurd rfl (h.2.2 f hf f (List.mem_singleton_self f))
      · exact hT
    refine ⟨hsplit, hlen, hsubT, hnd, fun i hi => ?_⟩
    have hvl : (vsF e he).length = (esF e he).length := hcyc.2.1.symm
    have hj := hcyc.2.2.2.2 i (by omega) (by omega)
    have heq : (esF e he).get ⟨i, by omega⟩ = esp.get ⟨i, hi⟩ := by simp [esp]
    have hmod : (i + 1) % (vsF e he).length = i + 1 := Nat.mod_eq_of_lt (by omega)
    rw [heq] at hj; simpa only [hmod] using hj
  -- Unique minimum-`T.dist` vertex `lca e he` on each fundamental cycle `vsF e he`!
  have hlca_ex : ∀ (e : Fin m) (he : e ∈ nonTree),
      ∃ a ∈ vsF e he, ∀ v ∈ vsF e he, v ≠ a →
        T.dist a < T.dist v ∧ v ≠ x ∧ T.parentV v ∈ vsF e he ∧
        ∃ fp, T.parentE v = some fp ∧ fp ∈ esF e he := by
    intro e he
    have hcyc := hF_cyc e he; have hge5 := (hF_odd_ge5 e he).2
    have hvl : (vsF e he).length = (esF e he).length := hcyc.2.1.symm
    obtain ⟨hsplit, hsplen_raw, hspT, hspnd, hspst⟩ := hF_split e he
    let esp := (esF e he).take ((esF e he).length - 1)
    have hsplen : esp.length = (esF e he).length - 1 := hsplen_raw
    have hpos_vs : 0 < (vsF e he).length := by omega
    obtain ⟨k0, _, hk0_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (vsF e he).length))
      (fun k => T.dist ((vsF e he).get k)) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hpos_vs⟩⟩)
    -- Unimodal upward from `k0`: for `1 ≤ t` with `k0.val + t < vs.length`,
    -- `T.dist vs[k0 + t] = T.dist vs[k0] + t` and `parentE vs[k0 + t] = some esp[k0 + t - 1]`.
    have hup : ∀ (t : ℕ) (_ht1 : 1 ≤ t) (ht : k0.val + t < (vsF e he).length),
        T.dist ((vsF e he).get ⟨k0.val + t, ht⟩) = T.dist ((vsF e he).get k0) + t ∧
        (vsF e he).get ⟨k0.val + t, ht⟩ ≠ x ∧
        T.parentV ((vsF e he).get ⟨k0.val + t, ht⟩) = (vsF e he).get ⟨k0.val + t - 1, by omega⟩ ∧
        T.parentE ((vsF e he).get ⟨k0.val + t, ht⟩) = some (esp.get ⟨k0.val + t - 1, by omega⟩) := by
      intro t
      induction t with
      | zero => intro h; omega
      | succ t ih =>
          intro _ ht
          by_cases ht0 : t = 0
          · subst ht0
            have hj := hspst k0.val (by omega)
            have h00 : (⟨k0.val, by omega⟩ : Fin (vsF e he).length) = k0 := Fin.ext rfl
            have h01 : (⟨k0.val + (0 + 1), ht⟩ : Fin (vsF e he).length) = ⟨k0.val + 1, by omega⟩ := Fin.ext rfl
            rcases bfsTree_edge_parent_dichotomy T (hspT _ (List.get_mem _ _)) hj with
              ⟨_, _, _, _, hd⟩ | ⟨hne, _, hpv, hpe, hd⟩
            · rw [h00] at hd
              have hmin := hk0_min ⟨k0.val + 1, by omega⟩ (Finset.mem_univ _); omega
            · rw [h00] at hd; rw [h01]; exact ⟨by omega, hne, hpv, hpe⟩
          · obtain ⟨hd_prev, _, _, hpe_prev⟩ := ih (by omega) (by omega)
            have hj := hspst (k0.val + t) (by omega)
            have hidx_s : (⟨k0.val + (t + 1), ht⟩ : Fin (vsF e he).length) = ⟨k0.val + t + 1, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            have hidx_p : (⟨k0.val + (t + 1) - 1, by omega⟩ : Fin (vsF e he).length) = ⟨k0.val + t, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            have hidx_e : (⟨k0.val + (t + 1) - 1, by omega⟩ : Fin esp.length) = ⟨k0.val + t, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rcases bfsTree_edge_parent_dichotomy T (hspT _ (List.get_mem _ _)) hj with
              ⟨_, _, _, hpe1, _⟩ | ⟨hne, _, hpv, hpe, hd⟩
            · have hsame := Option.some.inj (hpe_prev.symm.trans hpe1)
              have hinj := congrArg Fin.val (List.nodup_iff_injective_get.mp hspnd hsame)
              dsimp only at hinj; omega
            · rw [hidx_s, hidx_p, hidx_e]
              exact ⟨by omega, hne, hpv, hpe⟩
    -- Unimodal downward from `k0`: for `1 ≤ t` with `t ≤ k0.val`,
    -- `T.dist vs[k0 - t] = T.dist vs[k0] + t` and `parentE vs[k0 - t] = some esp[k0 - t]`.
    have hdn : ∀ (t : ℕ) (_ht1 : 1 ≤ t) (ht : t ≤ k0.val),
        T.dist ((vsF e he).get ⟨k0.val - t, by omega⟩) = T.dist ((vsF e he).get k0) + t ∧
        (vsF e he).get ⟨k0.val - t, by omega⟩ ≠ x ∧
        T.parentV ((vsF e he).get ⟨k0.val - t, by omega⟩) = (vsF e he).get ⟨k0.val - t + 1, by omega⟩ ∧
        T.parentE ((vsF e he).get ⟨k0.val - t, by omega⟩) = some (esp.get ⟨k0.val - t, by omega⟩) := by
      intro t
      induction t with
      | zero => intro h; omega
      | succ t ih =>
          intro _ ht
          by_cases ht0 : t = 0
          · subst ht0
            have hj := hspst (k0.val - 1) (by omega)
            have hidx : (⟨k0.val - 1 + 1, by omega⟩ : Fin (vsF e he).length) = k0 := Fin.ext (by dsimp only; omega)
            rw [hidx] at hj
            rcases bfsTree_edge_parent_dichotomy T (hspT _ (List.get_mem _ _)) hj with
              ⟨hne, _, hpv, hpe, hd⟩ | ⟨_, _, _, _, hd⟩
            · exact ⟨by omega, hne, by rw [hpv, hidx], hpe⟩
            · have hmin := hk0_min ⟨k0.val - 1, by omega⟩ (Finset.mem_univ _); omega
          · obtain ⟨hd_prev, _, _, hpe_prev⟩ := ih (by omega) (by omega)
            have hj := hspst (k0.val - (t + 1)) (by omega)
            have hidx : (⟨k0.val - (t + 1) + 1, by omega⟩ : Fin (vsF e he).length) = ⟨k0.val - t, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hidx] at hj
            rcases bfsTree_edge_parent_dichotomy T (hspT _ (List.get_mem _ _)) hj with
              ⟨hne, _, hpv, hpe, hd⟩ | ⟨_, _, _, hpe2, _⟩
            · exact ⟨by omega, hne, by rw [hpv, hidx], hpe⟩
            · have hsame := Option.some.inj (hpe_prev.symm.trans hpe2)
              have hinj := congrArg Fin.val (List.nodup_iff_injective_get.mp hspnd hsame)
              dsimp only at hinj; omega
    refine ⟨(vsF e he).get k0, List.get_mem _ _, fun v hv hne => ?_⟩
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hv
    have hk_ne : k.val ≠ k0.val := fun h => hne (congrArg (vsF e he).get (Fin.ext h))
    by_cases hgt : k0.val < k.val
    · obtain ⟨hd, hnx, hpv, hpe⟩ := hup (k.val - k0.val) (by omega) (by omega)
      have hkeq : (⟨k0.val + (k.val - k0.val), by omega⟩ : Fin (vsF e he).length) = k := Fin.ext (by dsimp only; omega)
      rw [hkeq] at hd hnx hpv hpe
      exact ⟨by omega, hnx, hpv ▸ List.get_mem _ _, esp.get ⟨k0.val + (k.val - k0.val) - 1, by omega⟩, hpe,
        by rw [hsplit]; exact List.mem_append_left _ (List.get_mem _ _)⟩
    · obtain ⟨hd, hnx, hpv, hpe⟩ := hdn (k0.val - k.val) (by omega) (by omega)
      have hkeq : (⟨k0.val - (k0.val - k.val), by omega⟩ : Fin (vsF e he).length) = k := Fin.ext (by dsimp only; omega)
      rw [hkeq] at hd hnx hpv hpe
      exact ⟨by omega, hnx, hpv ▸ List.get_mem _ _, esp.get ⟨k0.val - (k0.val - k.val), by omega⟩, hpe,
        by rw [hsplit]; exact List.mem_append_left _ (List.get_mem _ _)⟩
  choose lca hlca_mem hlca_spec using hlca_ex
  -- Pairwise vertex-disjointness of distinct fundamental cycles:
  have hF_disj : ∀ (e₁ : Fin m) (he₁ : e₁ ∈ nonTree) (e₂ : Fin m) (he₂ : e₂ ∈ nonTree),
      e₁ ≠ e₂ → Disjoint (vsF e₁ he₁).toFinset (vsF e₂ he₂).toFinset := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [List.mem_toFinset] at hz1 hz2
    have hinc2 : ∀ (e : Fin m) (he : e ∈ nonTree) (w : Fin n), w ∈ vsF e he →
        2 ≤ ((esF e he).toFinset ∩ (G.incEdges w ∩ G.internalEdges U)).card := by
      intro e he w hw
      obtain ⟨hcard2, hsubU⟩ := cycle_vertex_incEdges_card_two (hF_cyc e he) (hF_ge3 e he) (hF_inU e he) hw
      rw [← hcard2]
      exact Finset.card_le_card fun f hf =>
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hf).1,
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hf).2, hsubU (Finset.mem_inter.mp hf).1⟩⟩
    let S1 := (esF e₁ he₁).toFinset ∩ (G.incEdges z ∩ G.internalEdges U)
    let S2 := (esF e₂ he₂).toFinset ∩ (G.incEdges z ∩ G.internalEdges U)
    have hcard_u : (S1 ∪ S2).card ≤ 3 :=
      (Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)).trans
        (hsub3 z (hF_inU e₁ he₁ z hz1))
    have hcard_inter : 0 < (S1 ∩ S2).card := by
      have h1 := hinc2 e₁ he₁ z hz1; have h2 := hinc2 e₂ he₂ z hz2
      have hu := Finset.card_union_add_card_inter S1 S2; dsimp only [S1, S2] at hcard_u hu ⊢; omega
    obtain ⟨f_sh, hf_sh⟩ := Finset.card_pos.mp hcard_inter
    have hf1 : f_sh ∈ esF e₁ he₁ := List.mem_toFinset.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hf_sh).1).1
    have hf2 : f_sh ∈ esF e₂ he₂ := List.mem_toFinset.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hf_sh).2).1
    have hf_ne_e1 : f_sh ≠ e₁ := fun heq => by
      subst heq
      rcases hF_subT e₂ he₂ f_sh hf2 with h | h
      · exact hne h
      · exact (Finset.mem_sdiff.mp he₁).2 h
    have hf_ne_e2 : f_sh ≠ e₂ := fun heq => by
      subst heq
      rcases hF_subT e₁ he₁ f_sh hf1 with h | h
      · exact hne h.symm
      · exact (Finset.mem_sdiff.mp he₂).2 h
    obtain ⟨hes1_split, h1p_len_raw, h1p_T, h1p_nd, hstep1p⟩ := hF_split e₁ he₁
    obtain ⟨hes2_split, h2p_len_raw, h2p_T, h2p_nd, hstep2p⟩ := hF_split e₂ he₂
    let vs₁ := vsF e₁ he₁; let es1p := (esF e₁ he₁).take ((esF e₁ he₁).length - 1)
    let vs₂ := vsF e₂ he₂; let es2p := (esF e₂ he₂).take ((esF e₂ he₂).length - 1)
    have h1p_len : es1p.length = (esF e₁ he₁).length - 1 := h1p_len_raw
    have h2p_len : es2p.length = (esF e₂ he₂).length - 1 := h2p_len_raw
    have hcyc1 := hF_cyc e₁ he₁; have hcyc2 := hF_cyc e₂ he₂
    have hvs1_len : vs₁.length = (esF e₁ he₁).length := hcyc1.2.1.symm
    have hvs2_len : vs₂.length = (esF e₂ he₂).length := hcyc2.2.1.symm
    have hvs1_len' : (vsF e₁ he₁).length = (esF e₁ he₁).length := hcyc1.2.1.symm
    have hvs2_len' : (vsF e₂ he₂).length = (esF e₂ he₂).length := hcyc2.2.1.symm
    have hL1 := (hF_odd_ge5 e₁ he₁).2; have hL2 := (hF_odd_ge5 e₂ he₂).2
    have hf1p : f_sh ∈ es1p := (List.mem_append.mp (hes1_split ▸ hf1)).resolve_right (by simpa using hf_ne_e1)
    have hf2p : f_sh ∈ es2p := (List.mem_append.mp (hes2_split ▸ hf2)).resolve_right (by simpa using hf_ne_e2)
    let idxSet : Finset (Fin vs₁.length) := Finset.univ.filter fun i => vs₁.get i ∈ vs₂
    have hidx_card2 : 2 ≤ idxSet.card := by
      obtain ⟨k1, hk1⟩ := List.mem_iff_get.mp hf1p
      obtain ⟨k2, hk2⟩ := List.mem_iff_get.mp hf2p
      have hj1 := hstep1p k1.val k1.isLt; rw [hk1] at hj1
      have hj2 := hstep2p k2.val k2.isLt; rw [hk2] at hj2
      have hends_in2 : ∀ w, G.incVertex f_sh w → w ∈ vs₂ := fun w hw => by
        rcases hj2 with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rcases hw with h | h <;>
          [exact (h.symm.trans hu) ▸ List.get_mem _ _; exact (h.symm.trans hv) ▸ List.get_mem _ _;
           exact (h.symm.trans hu) ▸ List.get_mem _ _; exact (h.symm.trans hv) ▸ List.get_mem _ _]
      let iA : Fin vs₁.length := ⟨k1.val, by omega⟩
      let iB : Fin vs₁.length := ⟨k1.val + 1, by omega⟩
      have hiAB : iA ≠ iB := fun h => by have := congrArg Fin.val h; dsimp only [iA, iB] at this; omega
      have hpair : ({iA, iB} : Finset (Fin vs₁.length)) ⊆ idxSet :=
        Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hends_in2 _ (joins_iff_inc_other.mp hj1).1⟩,
          Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hends_in2 _ (joins_iff_inc_other.mp (joins_symm.mp hj1)).1⟩)⟩
      have := Finset.card_le_card hpair; rwa [Finset.card_pair hiAB] at this
    have hidx_ne : idxSet.Nonempty := Finset.card_pos.mp (by omega)
    let iMin := idxSet.min' hidx_ne; let iMax := idxSet.max' hidx_ne
    have hiMin_lt_Max : iMin.val < iMax.val := by
      have hle : iMin ≤ iMax := Finset.min'_le idxSet iMax (Finset.max'_mem idxSet hidx_ne)
      by_contra hge
      have heq : iMin = iMax := le_antisymm hle (Fin.le_iff_val_le_val.mpr (by omega))
      have hcard1 : idxSet.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
        have ha_le : a ≤ iMin := heq.symm ▸ Finset.le_max' idxSet a ha
        have hb_le : b ≤ iMin := heq.symm ▸ Finset.le_max' idxSet b hb
        exact (le_antisymm ha_le (Finset.min'_le idxSet a ha)).trans
          (le_antisymm hb_le (Finset.min'_le idxSet b hb)).symm
      omega
    let i0 := iMin.val; let i1 := iMax.val
    obtain ⟨jA, hjA⟩ := List.mem_iff_get.mp (Finset.mem_filter.mp (Finset.min'_mem idxSet hidx_ne)).2
    obtain ⟨jB, hjB⟩ := List.mem_iff_get.mp (Finset.mem_filter.mp (Finset.max'_mem idxSet hidx_ne)).2
    have hjAB_ne : jA.val ≠ jB.val := fun heq => by
      have h1 : vs₁.get iMin = vs₁.get iMax := by rw [← hjA, ← hjB]; congr 1; exact Fin.ext heq
      have h2 := congrArg Fin.val (List.nodup_iff_injective_get.mp hcyc1.2.2.1 h1); omega
    let flip : Bool := decide (jB.val < jA.val)
    let vs₂' : List (Fin n) := if flip then vs₂.reverse else vs₂
    let es2p' : List (Fin m) := if flip then es2p.reverse else es2p
    let j0 : ℕ := if flip then vs₂.length - 1 - jA.val else jA.val
    let j1 : ℕ := if flip then vs₂.length - 1 - jB.val else jB.val
    have hvs2'_eq_len : vs₂'.length = vs₂.length := by dsimp only [vs₂']; split_ifs <;> simp
    have hes2'_eq_len : es2p'.length = es2p.length := by dsimp only [es2p']; split_ifs <;> simp
    have hvs2'_len : vs₂'.length = es2p'.length + 1 := by omega
    have hj0_lt_j1 : j0 < j1 := by
      dsimp only [j0, j1, flip]; split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> omega
    have hj1_lt : j1 < vs₂'.length := by
      dsimp only [j1, vs₂', flip]; split_ifs
      · simp; omega
      · exact jB.isLt
    have hvs2'_nd : vs₂'.Nodup := by
      dsimp only [vs₂']; split_ifs
      · exact List.nodup_reverse.mpr hcyc2.2.2.1
      · exact hcyc2.2.2.1
    have hes2'_nd : es2p'.Nodup := by
      dsimp only [es2p']; split_ifs
      · exact List.nodup_reverse.mpr h2p_nd
      · exact h2p_nd
    have hes2'_T : ∀ f ∈ es2p', f ∈ T.edges := fun f hf => by
      dsimp only [es2p'] at hf; split_ifs at hf
      · exact h2p_T f (List.mem_reverse.mp hf)
      · exact h2p_T f hf
    have hvs2'_mem : ∀ w, w ∈ vs₂' ↔ w ∈ vs₂ := fun w => by dsimp only [vs₂']; split_ifs <;> simp
    have hvs2'_j0 : vs₂'.get ⟨j0, by omega⟩ = vs₁.get iMin := by
      rw [List.get_eq_getElem]; by_cases hfl : flip = true
      · simp only [vs₂', j0, hfl, ↓reduceIte, List.getElem_reverse]
        rw [← hjA, List.get_eq_getElem]; congr 1; omega
      · simp only [vs₂', j0, hfl]; exact hjA
    have hvs2'_j1 : vs₂'.get ⟨j1, by omega⟩ = vs₁.get iMax := by
      rw [List.get_eq_getElem]; by_cases hfl : flip = true
      · simp only [vs₂', j1, hfl, ↓reduceIte, List.getElem_reverse]
        rw [← hjB, List.get_eq_getElem]; congr 1; omega
      · simp only [vs₂', j1, hfl]; exact hjB
    have hstep2p' : ∀ i (hi : i < es2p'.length),
        G.joins (es2p'.get ⟨i, hi⟩) (vs₂'.get ⟨i, by omega⟩) (vs₂'.get ⟨i + 1, by omega⟩) := by
      intro i hi; simp only [List.get_eq_getElem]
      by_cases hfl : flip = true
      · simp only [es2p', vs₂', hfl, ↓reduceIte, List.getElem_reverse]
        have hk : es2p.length - 1 - i < es2p.length := by simp [es2p', hfl] at hi; omega
        have hj := hstep2p (es2p.length - 1 - i) hk; simp only [List.get_eq_getElem] at hj
        have harg1 : vs₂[vs₂.length - 1 - (i + 1)] = vs₂[es2p.length - 1 - i] := by congr 1; omega
        have harg2 : vs₂[vs₂.length - 1 - i] = vs₂[es2p.length - 1 - i + 1] := by congr 1; omega
        rw [harg1, harg2]; exact joins_symm.mp hj
      · simp only [es2p', vs₂', hfl, Bool.false_eq_true, ↓reduceIte]
        simpa only [List.get_eq_getElem] using hstep2p i (by rw [h2p_len_raw, ← h2p_len, ← hes2'_eq_len]; exact hi)
    have hclose2' : G.joins e₂ (vs₂'.get ⟨es2p'.length, by omega⟩) (vs₂'.get ⟨0, by omega⟩) := by
      have hcl := hcyc2.2.2.2.2 es2p.length (by omega) (by omega)
      have he2_l : (esF e₂ he₂).get ⟨es2p.length, by omega⟩ = e₂ := by
        rw [show (⟨es2p.length, by omega⟩ : Fin (esF e₂ he₂).length) =
          ⟨(esF e₂ he₂).length - 1, by omega⟩ from Fin.ext (by dsimp only; exact h2p_len)]
        exact hF_last_get e₂ he₂
      have hmod : (es2p.length + 1) % (vsF e₂ he₂).length = 0 := by
        rw [show es2p.length + 1 = (vsF e₂ he₂).length by omega]; exact Nat.mod_self _
      rw [he2_l] at hcl
      have hcl' : G.joins e₂ (vs₂.get ⟨es2p.length, by omega⟩) (vs₂.get ⟨0, by omega⟩) := by simpa only [hmod] using hcl
      simp only [List.get_eq_getElem] at hcl' ⊢
      by_cases hfl : flip = true
      · simp only [vs₂', es2p', hfl, ↓reduceIte, List.getElem_reverse, List.length_reverse]
        have h0' : vs₂.length - 1 - es2p.length = 0 := by omega
        have h1' : vs₂.length - 1 - 0 = es2p.length := by omega
        simp only [h0', h1']; exact joins_symm.mp hcl'
      · simp only [vs₂', es2p', hfl, Bool.false_eq_true, ↓reduceIte]; exact hcl'
    let subV1 := (vs₁.drop i0).take (i1 - i0 + 1); let subE1 := (es1p.drop i0).take (i1 - i0)
    let subV2 := (vs₂'.drop j0).take (j1 - j0 + 1); let subE2 := (es2p'.drop j0).take (j1 - j0)
    have hsubV1_len : subV1.length = i1 - i0 + 1 := by simp [subV1, Nat.min_eq_left (by omega : i1 - i0 + 1 ≤ vs₁.length - i0)]
    have hsubE1_len : subE1.length = i1 - i0 := by simp [subE1, Nat.min_eq_left (by omega : i1 - i0 ≤ es1p.length - i0)]
    have hsubV2_len : subV2.length = j1 - j0 + 1 := by simp [subV2, Nat.min_eq_left (by omega : j1 - j0 + 1 ≤ vs₂'.length - j0)]
    have hsubE2_len : subE2.length = j1 - j0 := by simp [subE2, Nat.min_eq_left (by omega : j1 - j0 ≤ es2p'.length - j0)]
    have hsub_eq : subV1 = subV2 := by
      refine T.unique_simple_path subV1 subV2 subE1 subE2 (by omega) (by omega)
        hcyc1.2.2.1.drop.take hvs2'_nd.drop.take
        (fun f hf => h1p_T f (List.mem_of_mem_drop (List.mem_of_mem_take hf)))
        (fun f hf => hes2'_T f (List.mem_of_mem_drop (List.mem_of_mem_take hf)))
        (fun k hk => by
          have h1 : subE1.get ⟨k, hk⟩ = es1p.get ⟨i0 + k, by omega⟩ := by simp [subE1]
          have h2 : subV1.get ⟨k, by omega⟩ = vs₁.get ⟨i0 + k, by omega⟩ := by simp [subV1]
          have h3 : subV1.get ⟨k + 1, by omega⟩ = vs₁.get ⟨i0 + k + 1, by omega⟩ := by
            simp only [List.get_eq_getElem, subV1, List.getElem_take, List.getElem_drop, add_assoc]
          rw [h1, h2, h3]; exact hstep1p (i0 + k) (by omega))
        (fun k hk => by
          have h1 : subE2.get ⟨k, hk⟩ = es2p'.get ⟨j0 + k, by omega⟩ := by simp [subE2]
          have h2 : subV2.get ⟨k, by omega⟩ = vs₂'.get ⟨j0 + k, by omega⟩ := by simp [subV2]
          have h3 : subV2.get ⟨k + 1, by omega⟩ = vs₂'.get ⟨j0 + k + 1, by omega⟩ := by
            simp only [List.get_eq_getElem, subV2, List.getElem_take, List.getElem_drop, add_assoc]
          rw [h1, h2, h3]; exact hstep2p' (j0 + k) (by omega)) ?_ ?_
      · have h1 : subV1.get ⟨0, by omega⟩ = vs₁.get iMin := by simp [subV1, i0]
        have h2 : subV2.get ⟨0, by omega⟩ = vs₂'.get ⟨j0, by omega⟩ := by simp [subV2]
        rw [h1, h2, hvs2'_j0]
      · have h1 : subV1.get ⟨subE1.length, by omega⟩ = vs₁.get iMax := by
          simp only [subV1, list_get_take, list_get_drop, hsubE1_len]; congr 1; exact Fin.ext (by dsimp only [i0, i1]; omega)
        have h2 : subV2.get ⟨subE2.length, by omega⟩ = vs₂'.get ⟨j1, by omega⟩ := by
          simp only [subV2, list_get_take, list_get_drop, hsubE2_len]; congr 1; exact Fin.ext (by dsimp only; omega)
        rw [h1, h2, hvs2'_j1]
    have hq_eq : j1 - j0 = i1 - i0 := by have := congrArg List.length hsub_eq; omega
    have hcl1 : G.joins e₁ (vs₁.get ⟨es1p.length, by omega⟩) (vs₁.get ⟨0, by omega⟩) := by
      have hj := hcyc1.2.2.2.2 es1p.length (by omega) (by omega)
      have he1_l : (esF e₁ he₁).get ⟨es1p.length, by omega⟩ = e₁ := by
        rw [show (⟨es1p.length, by omega⟩ : Fin (esF e₁ he₁).length) =
          ⟨(esF e₁ he₁).length - 1, by omega⟩ from Fin.ext (by dsimp only; exact h1p_len)]
        exact hF_last_get e₁ he₁
      have hmod : (es1p.length + 1) % (vsF e₁ he₁).length = 0 := by
        rw [show es1p.length + 1 = (vsF e₁ he₁).length by omega]; exact Nat.mod_self _
      rw [he1_l] at hj; simpa only [hmod] using hj
    obtain ⟨vsNew, esNew, hNew_even, hvsNew_inU, _⟩ :=
      outer_even_cycle_from_shared_subpath U hsimp vs₁ vs₂' es1p es2p' e₁ e₂ i0 i1 j0 j1
        (by omega) hvs2'_len hiMin_lt_Max iMax.isLt hj0_lt_j1 hj1_lt hq_eq
        hcyc1.2.2.1 hvs2'_nd h1p_nd hes2'_nd hne
        (fun hm => (Finset.mem_sdiff.mp he₁).2 (h1p_T e₁ hm))
        (fun hm => (Finset.mem_sdiff.mp he₁).2 (hes2'_T e₁ hm))
        (fun hm => (Finset.mem_sdiff.mp he₂).2 (hes2'_T e₂ hm))
        (hF_inU e₁ he₁) (fun w hw => hF_inU e₂ he₂ w ((hvs2'_mem w).mp hw))
        (fun k hk =>
          have hk_in : k ∈ idxSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hvs2'_mem _).mp hk⟩
          ⟨Finset.min'_le idxSet k hk_in, Finset.le_max' idxSet k hk_in⟩)
        (by simpa [hcyc1.2.1] using (hF_odd_ge5 e₁ he₁).1)
        (by rw [hvs2'_eq_len]; simpa [hcyc2.2.1] using (hF_odd_ge5 e₂ he₂).1)
        hstep1p hstep2p' hcl1 hclose2' hvs2'_j0 hvs2'_j1
    exact hnoEven_all vsNew esNew hvsNew_inU hNew_even
  -- `5 * |nonTree| ≤ |U|` and `|E(U)| = (|U| - 1) + |nonTree|`:
  have h5q : 5 * nonTree.card ≤ U.card := by
    have hdisj_attach : (nonTree.attach : Set {e : Fin m // e ∈ nonTree}).PairwiseDisjoint
        (fun e => (vsF e.val e.property).toFinset) := fun a _ b _ hne =>
      hF_disj a.val a.property b.val b.property (fun h => hne (Subtype.ext h))
    have hbi_sub : nonTree.attach.biUnion (fun e => (vsF e.val e.property).toFinset) ⊆ U := by
      intro w hw; rcases Finset.mem_biUnion.mp hw with ⟨e, _, hwe⟩
      exact hF_inU e.val e.property w (List.mem_toFinset.mp hwe)
    calc 5 * nonTree.card
        = ∑ _e ∈ nonTree.attach, 5 := by rw [Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ nonTree.attach, (vsF e.val e.property).toFinset.card := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [List.toFinset_card_of_nodup (hF_cyc e.val e.property).2.2.1, ← (hF_cyc e.val e.property).2.1]
          exact (hF_odd_ge5 e.val e.property).2
      _ = (nonTree.attach.biUnion (fun e => (vsF e.val e.property).toFinset)).card :=
          (Finset.card_biUnion hdisj_attach).symm
      _ ≤ U.card := Finset.card_le_card hbi_sub
  have hEU_eq : (G.internalEdges U).card = (U.card - 1) + nonTree.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card T.hedges_sub
    have h2 := T.hcard
    have hpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨x, T.hx_mem⟩
    change nonTree.card + T.edges.card = (G.internalEdges U).card at h1; omega
  exact ⟨vsF, esF, lca, fun e he => ⟨hF_cyc e he, (hF_odd_ge5 e he).1, (hF_odd_ge5 e he).2,
    hF_inU e he, hF_mem e he, hF_subT e he, hlca_mem e he, hlca_spec e he⟩, hF_disj, h5q, hEU_eq⟩

/-- Helper: small-distance (`r = 0, 1, 2`) attachment obstructions from `eq:triple` and `at_most_one_shortExtPath`:
For a shortest simple even cycle `C = (vs, es)` of length `ℓ ≥ 10` in a cubic, simple, triangle-free `G[W]`
and `U ⊆ W` disjoint from `C`:
1. Every `v ∈ U` has `att(v) ≤ 2` (`r = 0`);
2. At most ONE `v ∈ U` has `att(v) = 2` (uniqueness of 2-edge ears);
3. No adjacent pair `w — y` in `U` has `att(w) = 2 ∧ att(y) ≥ 1` (`r = 1`);
4. No 2-edge simple path `p₀ — p₁ — p₂` in `U` has (`att(p₀) = 2 ∧ att(p₂) ≥ 1`) OR
   (`att(p₀) ≥ 1 ∧ att(p₁) ≥ 1 ∧ att(p₂) ≥ 1`) (`r = 2`)! -/
lemma small_dist_attachments_impossible {G : Multigraph n m} (hcubic : G.IsCubic)
    {W U : Finset (Fin n)} {vs : List (Fin n)} {es : List (Fin m)}
    (hcyc : G.IsSimpleEvenCycle vs es) (hL10 : 10 ≤ es.length)
    (hvsW : ∀ v ∈ vs, v ∈ W) (hUW : U ⊆ W) (hdisj : Disjoint U vs.toFinset)
    (hsimp : IsSimpleTriangleFreeOn G W)
    (hshort : HasNoShortEvenCycleOn G W (es.length - 1)) :
    let att := fun v : Fin n => (G.edgesBetween {v} vs.toFinset).card
    (∀ v ∈ U, att v ≤ 2) ∧
    (∀ v₁ ∈ U, ∀ v₂ ∈ U, att v₁ = 2 → att v₂ = 2 → v₁ = v₂) ∧
    (∀ w ∈ U, ∀ y ∈ U, ∀ f, G.joins f w y → att w = 2 → att y ≥ 1 → False) ∧
    (∀ p₀ ∈ U, ∀ p₁ ∈ U, ∀ p₂ ∈ U, ∀ f₁ f₂,
      p₀ ≠ p₁ → p₁ ≠ p₂ → p₀ ≠ p₂ → f₁ ≠ f₂ →
      G.joins f₁ p₀ p₁ → G.joins f₂ p₁ p₂ →
      (att p₀ = 2 ∧ att p₂ ≥ 1 ∨ att p₀ ≥ 1 ∧ att p₁ ≥ 1 ∧ att p₂ ≥ 1) → False) := by
  classical
  intro att
  have hatt_sub_U : ∀ v ∈ U, G.edgesBetween {v} vs.toFinset ⊆ G.edgesBetween U vs.toFinset := by
    intro v hv e he
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases (Finset.mem_filter.mp he).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(Finset.mem_singleton.mp h1) ▸ hv, h2⟩
    · exact Or.inr ⟨(Finset.mem_singleton.mp h1) ▸ hv, h2⟩
  -- Helper: from `e ∈ edgesBetween {v} vs.toFinset` extract `pos : Fin vs.length` with `G.joins e (vs.get pos) v`.
  have hpos_of_att : ∀ (v : Fin n) (e : Fin m), e ∈ G.edgesBetween {v} vs.toFinset →
      ∃ idx : Fin vs.length, G.joins e (vs.get idx) v := by
    intro v e he
    rcases (Finset.mem_filter.mp he).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp h2)
      exact ⟨idx, Or.inr ⟨Finset.mem_singleton.mp h1, hidx.symm⟩⟩
    · obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp h2)
      exact ⟨idx, Or.inl ⟨hidx.symm, Finset.mem_singleton.mp h1⟩⟩
  -- Distinct attachment edges from `U` always have distinct endpoints on `C`!
  have hpos_inj_U : ∀ {e₁ e₂ : Fin m} {v₁ v₂ : Fin n} {i₁ i₂ : Fin vs.length},
      v₁ ∈ U → v₂ ∈ U →
      e₁ ∈ G.edgesBetween {v₁} vs.toFinset → e₂ ∈ G.edgesBetween {v₂} vs.toFinset →
      G.joins e₁ (vs.get i₁) v₁ → G.joins e₂ (vs.get i₂) v₂ →
      i₁ = i₂ → e₁ = e₂ := by
    intro e₁ e₂ v₁ v₂ i₁ i₂ hv1 hv2 he1 he2 hj1 hj2 hi
    subst hi
    exact (attachment_ends_distinct hcubic hcyc.1 U hdisj).1 e₁ (hatt_sub_U v₁ hv1 he1)
      e₂ (hatt_sub_U v₂ hv2 he2) (vs.get i₁) (List.mem_toFinset.mpr (List.get_mem _ _))
      (joins_iff_inc_other.mp hj1).1 (joins_iff_inc_other.mp hj2).1
  -- Disjointness of `edgesBetween {v₁} C` and `edgesBetween {v₂} C` for `v₁ ≠ v₂` in `U`:
  have hatt_disj : ∀ {v₁ v₂ : Fin n}, v₁ ∈ U → v₂ ∈ U → v₁ ≠ v₂ →
      Disjoint (G.edgesBetween {v₁} vs.toFinset) (G.edgesBetween {v₂} vs.toFinset) := by
    intro v₁ v₂ hv1 hv2 hne
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨i1, hj1⟩ := hpos_of_att v₁ e he1
    obtain ⟨i2, hj2⟩ := hpos_of_att v₂ e he2
    have hv1_nC : v₁ ∉ vs := fun hm => Finset.disjoint_left.mp hdisj hv1 (List.mem_toFinset.mpr hm)
    have hv2_nC : v₂ ∉ vs := fun hm => Finset.disjoint_left.mp hdisj hv2 (List.mem_toFinset.mpr hm)
    rcases hj1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hj2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact hne (h2.symm.trans h4)
    · exact hv1_nC (by rw [← h2, h4]; exact List.get_mem _ _)
    · exact hv2_nC (by rw [← h4, h2]; exact List.get_mem _ _)
    · exact hne (h1.symm.trans h3)
  -- Helper: from `att v ≥ 2`, extract two distinct edges `e₁ ≠ e₂` in `edgesBetween {v} C`.
  have htwo_att : ∀ {v : Fin n}, 2 ≤ att v →
      ∃ e₁ e₂, e₁ ≠ e₂ ∧ e₁ ∈ G.edgesBetween {v} vs.toFinset ∧ e₂ ∈ G.edgesBetween {v} vs.toFinset := by
    intro v h2
    obtain ⟨S2, hS2_sub, hS2_card⟩ := Finset.exists_subset_card_eq h2
    obtain ⟨e₁, e₂, hne, rfl⟩ := Finset.card_eq_two.mp hS2_card
    exact ⟨e₁, e₂, hne, hS2_sub (Finset.mem_insert_self _ _), hS2_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  -- (1) `att v ≤ 2` (`r = 0`):
  have h1 : ∀ v ∈ U, att v ≤ 2 := by
    intro v hv
    by_contra hgt
    have h3 : 3 ≤ att v := by omega
    obtain ⟨S3, hS3_sub, hS3_card⟩ := Finset.exists_subset_card_eq h3
    let eEq : Fin 3 ≃ {f : Fin m // f ∈ S3} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS3_card])).symm
    let f3 : Fin 3 → Fin m := fun k => (eEq k).val
    have hf3_att : ∀ k, f3 k ∈ G.edgesBetween {v} vs.toFinset := fun k => hS3_sub (eEq k).property
    have hf3_inj : Function.Injective f3 := fun a b hab => eEq.injective (Subtype.ext hab)
    let pos3 : Fin 3 → Fin vs.length := fun k => (hpos_of_att v (f3 k) (hf3_att k)).choose
    have hpos3_jo : ∀ k, G.joins (f3 k) (vs.get (pos3 k)) v := fun k => (hpos_of_att v (f3 k) (hf3_att k)).choose_spec
    have hpos3_inj : Function.Injective pos3 := fun a b hab =>
      hf3_inj (hpos_inj_U hv hv (hf3_att a) (hf3_att b) (hpos3_jo a) (hpos3_jo b) hab)
    exact three_close_attachments_impossible hcyc hvsW hUW hdisj hshort 0 (by omega)
      (fun _ => v) f3 pos3 (fun _ => 0) hpos3_inj hf3_inj hpos3_jo
      (fun _ _ _ => ⟨[v], [], rfl, List.nodup_singleton v, List.nodup_nil, by simp [hv], rfl, rfl,
        fun i hi => by simp at hi, le_rfl, ⟨0, rfl⟩⟩)
  -- (2) At most ONE `v ∈ U` has `att v = 2` (by `at_most_one_shortExtPath`):
  have h2 : ∀ v₁ ∈ U, ∀ v₂ ∈ U, att v₁ = 2 → att v₂ = 2 → v₁ = v₂ := by
    intro v₁ hv1 v₂ hv2 ha1 ha2
    by_contra hne
    have hmk_ear : ∀ (v : Fin n) (hv : v ∈ U), att v = 2 →
        ∃ P : ShortExtPath G W vs es, P.extVert = some v ∧ ∀ f ∈ P.edges, f ∈ G.edgesBetween {v} vs.toFinset := by
      intro v hv hav
      obtain ⟨e₁, e₂, hene, he1, he2⟩ := htwo_att (by omega : 2 ≤ att v)
      obtain ⟨i₁, hj1⟩ := hpos_of_att v e₁ he1
      obtain ⟨i₂, hj2⟩ := hpos_of_att v e₂ he2
      have hi12 : i₁ ≠ i₂ := fun heq => hene (hpos_inj_U hv hv he1 he2 hj1 hj2 heq)
      have hv_nC : v ∉ vs := fun hm => Finset.disjoint_left.mp hdisj hv (List.mem_toFinset.mpr hm)
      refine ⟨⟨i₁, i₂, hi12, some v, [e₁, e₂], ⟨e₁, e₂, rfl, hene, hUW hv, hv_nC, hj1, joins_symm.mp hj2⟩⟩, rfl, ?_⟩
      intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> assumption
    obtain ⟨P₁, hP1_ext, hP1_att⟩ := hmk_ear v₁ hv1 ha1
    obtain ⟨P₂, hP2_ext, hP2_att⟩ := hmk_ear v₂ hv2 ha2
    have hdiff : P₁.edges.toFinset ≠ P₂.edges.toFinset := by
      intro heq
      have hne1 : P₁.edges ≠ [] := by
        have hs := P₁.hspec; rw [hP1_ext] at hs; rcases hs with ⟨_, _, hed, _⟩; simp [hed]
      obtain ⟨f, hf1⟩ := List.exists_mem_of_ne_nil P₁.edges hne1
      have hf2 : f ∈ P₂.edges := List.mem_toFinset.mp (heq ▸ List.mem_toFinset.mpr hf1)
      exact Finset.disjoint_left.mp (hatt_disj hv1 hv2 hne) (hP1_att f hf1) (hP2_att f hf2)
    exact at_most_one_shortExtPath hcubic hcyc hL10 hvsW hsimp hshort P₁ P₂ hdiff
  -- (3) No adjacent `w — y` in `U` with `att w = 2` and `att y ≥ 1` (`r = 1`):
  have h3 : ∀ w ∈ U, ∀ y ∈ U, ∀ f, G.joins f w y → att w = 2 → att y ≥ 1 → False := by
    intro w hw y hy f hjo haw hay
    have hwy : w ≠ y := fun heq => by
      subst heq; rcases hjo with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> exact G.loopless f (hu.trans hv.symm)
    obtain ⟨e0, e1, he01, he0, he1⟩ := htwo_att (by omega : 2 ≤ att w)
    obtain ⟨e2, he2⟩ := Finset.card_pos.mp (by omega : 0 < att y)
    let a3 : Fin 3 → Fin n := fin3Fun w w y
    let f3 : Fin 3 → Fin m := fin3Fun e0 e1 e2
    let depth3 : Fin 3 → ℕ := fin3Fun 0 0 1
    have hf3_att : ∀ k : Fin 3, f3 k ∈ G.edgesBetween {a3 k} vs.toFinset := by
      intro k; match k with | ⟨0, _⟩ => exact he0 | ⟨1, _⟩ => exact he1 | ⟨2, _⟩ => exact he2
    have ha3_U : ∀ k : Fin 3, a3 k ∈ U := by
      intro k; match k with | ⟨0, _⟩ => exact hw | ⟨1, _⟩ => exact hw | ⟨2, _⟩ => exact hy
    have hf3_inj : Function.Injective f3 := by
      intro p q hpq
      match p, q with
      | ⟨0, _⟩, ⟨0, _⟩ => rfl
      | ⟨0, _⟩, ⟨1, _⟩ => exact absurd hpq he01
      | ⟨0, _⟩, ⟨2, _⟩ => dsimp only [f3, fin3Fun] at hpq; exact absurd (hpq ▸ he0) (Finset.disjoint_right.mp (hatt_disj hw hy hwy) he2)
      | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hpq.symm he01
      | ⟨1, _⟩, ⟨1, _⟩ => rfl
      | ⟨1, _⟩, ⟨2, _⟩ => dsimp only [f3, fin3Fun] at hpq; exact absurd (hpq ▸ he1) (Finset.disjoint_right.mp (hatt_disj hw hy hwy) he2)
      | ⟨2, _⟩, ⟨0, _⟩ => dsimp only [f3, fin3Fun] at hpq; exact absurd (hpq.symm ▸ he0) (Finset.disjoint_right.mp (hatt_disj hw hy hwy) he2)
      | ⟨2, _⟩, ⟨1, _⟩ => dsimp only [f3, fin3Fun] at hpq; exact absurd (hpq.symm ▸ he1) (Finset.disjoint_right.mp (hatt_disj hw hy hwy) he2)
      | ⟨2, _⟩, ⟨2, _⟩ => rfl
    let pos3 : Fin 3 → Fin vs.length := fun k => (hpos_of_att (a3 k) (f3 k) (hf3_att k)).choose
    have hpos3_jo : ∀ k, G.joins (f3 k) (vs.get (pos3 k)) (a3 k) := fun k => (hpos_of_att (a3 k) (f3 k) (hf3_att k)).choose_spec
    have hpos3_inj : Function.Injective pos3 := fun p q hpq =>
      hf3_inj (hpos_inj_U (ha3_U p) (ha3_U q) (hf3_att p) (hf3_att q) (hpos3_jo p) (hpos3_jo q) hpq)
    refine three_close_attachments_impossible hcyc hvsW hUW hdisj hshort 1 (by omega)
      a3 f3 pos3 depth3 hpos3_inj hf3_inj hpos3_jo ?_
    intro p q hpq
    match p, q with
    | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hpq
    | ⟨0, _⟩, ⟨1, _⟩ => exact ⟨[w], [], rfl, List.nodup_singleton w, List.nodup_nil, by simp [hw], rfl, rfl,
        fun i hi => by simp at hi, by simp, ⟨0, rfl⟩⟩
    | ⟨0, _⟩, ⟨2, _⟩ => exact ⟨[w, y], [f], rfl, by simp [hwy], List.nodup_singleton f, by simp [hw, hy], rfl, rfl,
        fun i hi => by
          have hi0 : i = 0 := by simp only [List.length_singleton] at hi; omega
          subst hi0; simpa using hjo,
        le_rfl, ⟨1, by simp [depth3, fin3Fun]⟩⟩
    | ⟨1, _⟩, ⟨0, _⟩ => exact ⟨[w], [], rfl, List.nodup_singleton w, List.nodup_nil, by simp [hw], rfl, rfl,
        fun i hi => by simp at hi, by simp, ⟨0, rfl⟩⟩
    | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hpq
    | ⟨1, _⟩, ⟨2, _⟩ => exact ⟨[w, y], [f], rfl, by simp [hwy], List.nodup_singleton f, by simp [hw, hy], rfl, rfl,
        fun i hi => by
          have hi0 : i = 0 := by simp only [List.length_singleton] at hi; omega
          subst hi0; simpa using hjo,
        le_rfl, ⟨1, by simp [depth3, fin3Fun]⟩⟩
    | ⟨2, _⟩, ⟨0, _⟩ => exact ⟨[y, w], [f], rfl, by simp [hwy.symm], List.nodup_singleton f, by simp [hw, hy], rfl, rfl,
        fun i hi => by
          have hi0 : i = 0 := by simp only [List.length_singleton] at hi; omega
          subst hi0; simpa using joins_symm.mp hjo,
        le_rfl, ⟨1, by simp [depth3, fin3Fun]⟩⟩
    | ⟨2, _⟩, ⟨1, _⟩ => exact ⟨[y, w], [f], rfl, by simp [hwy.symm], List.nodup_singleton f, by simp [hw, hy], rfl, rfl,
        fun i hi => by
          have hi0 : i = 0 := by simp only [List.length_singleton] at hi; omega
          subst hi0; simpa using joins_symm.mp hjo,
        le_rfl, ⟨1, by simp [depth3, fin3Fun]⟩⟩
    | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl hpq
  -- (4) No 2-edge simple path `p₀ — p₁ — p₂` in `U` with `(att p₀ = 2 ∧ att p₂ ≥ 1)` OR `(att p₀, p₁, p₂ ≥ 1)` (`r = 2`):
  have h4 : ∀ p₀ ∈ U, ∀ p₁ ∈ U, ∀ p₂ ∈ U, ∀ f₁ f₂,
      p₀ ≠ p₁ → p₁ ≠ p₂ → p₀ ≠ p₂ → f₁ ≠ f₂ →
      G.joins f₁ p₀ p₁ → G.joins f₂ p₁ p₂ →
      (att p₀ = 2 ∧ att p₂ ≥ 1 ∨ att p₀ ≥ 1 ∧ att p₁ ≥ 1 ∧ att p₂ ≥ 1) → False := by
    intro p₀ hp0 p₁ hp1 p₂ hp2 f₁ f₂ h01 h12 h02 hf12 hj1 hj2 hcase
    let V3 : Fin 3 → Fin n := fin3Fun p₀ p₁ p₂
    let D3 : Fin 3 → ℕ := fin3Fun 0 1 2
    have htree_path : ∀ (a b : Fin 3),
        ∃ (pv : List (Fin n)) (pe : List (Fin m)) (_hpl : pv.length = pe.length + 1),
          pv.Nodup ∧ pe.Nodup ∧ (∀ v ∈ pv, v ∈ U) ∧
          pv.get ⟨0, by omega⟩ = V3 a ∧ pv.get ⟨pe.length, by omega⟩ = V3 b ∧
          (∀ i (hi : i < pe.length), G.joins (pe.get ⟨i, hi⟩) (pv.get ⟨i, by omega⟩) (pv.get ⟨i + 1, by omega⟩)) ∧
          pe.length ≤ 2 ∧ Even (pe.length + D3 a + D3 b) := by
      intro a b
      match a, b with
      | ⟨0, _⟩, ⟨0, _⟩ => exact ⟨[p₀], [], rfl, List.nodup_singleton _, List.nodup_nil, by simp [hp0], rfl, rfl,
          fun _ hi => by simp at hi, by simp, ⟨0, rfl⟩⟩
      | ⟨0, _⟩, ⟨1, _⟩ => exact ⟨[p₀, p₁], [f₁], rfl, by simp [h01], List.nodup_singleton _, by simp [hp0, hp1], rfl, rfl,
          fun i hi => by
            have hi0 : i = 0 := by simp only [List.length_singleton] at hi; omega
            subst hi0; exact hj1,
          by simp, ⟨1, by simp [D3, fin3Fun]⟩⟩
      | ⟨0, _⟩, ⟨2, _⟩ => exact ⟨[p₀, p₁, p₂], [f₁, f₂], rfl, by simp [h01, h12, h02], by simp [hf12], by simp [hp0, hp1, hp2], rfl, rfl,
          fun i hi => by
            rcases (show i = 0 ∨ i = 1 by simp only [List.length_cons, List.length_nil] at hi; omega) with rfl | rfl
            · exact hj1
            · exact hj2,
          le_rfl, ⟨2, by simp [D3, fin3Fun]⟩⟩
      | ⟨1, _⟩, ⟨0, _⟩ => exact ⟨[p₁, p₀], [f₁], rfl, by simp [h01.symm], List.nodup_singleton _, by simp [hp0, hp1], rfl, rfl,
          fun i hi => by
            have hi0 : i = 0 := by simp only [List.length_singleton] at hi; omega
            subst hi0; exact joins_symm.mp hj1,
          by simp, ⟨1, by simp [D3, fin3Fun]⟩⟩
      | ⟨1, _⟩, ⟨1, _⟩ => exact ⟨[p₁], [], rfl, List.nodup_singleton _, List.nodup_nil, by simp [hp1], rfl, rfl,
          fun _ hi => by simp at hi, by simp, ⟨1, rfl⟩⟩
      | ⟨1, _⟩, ⟨2, _⟩ => exact ⟨[p₁, p₂], [f₂], rfl, by simp [h12], List.nodup_singleton _, by simp [hp1, hp2], rfl, rfl,
          fun i hi => by
            have hi0 : i = 0 := by simp only [List.length_singleton] at hi; omega
            subst hi0; exact hj2,
          by simp, ⟨2, by simp [D3, fin3Fun]⟩⟩
      | ⟨2, _⟩, ⟨0, _⟩ => exact ⟨[p₂, p₁, p₀], [f₂, f₁], rfl, by simp [h01.symm, h12.symm, h02.symm], by simp [hf12.symm], by simp [hp0, hp1, hp2], rfl, rfl,
          fun i hi => by
            rcases (show i = 0 ∨ i = 1 by simp only [List.length_cons, List.length_nil] at hi; omega) with rfl | rfl
            · exact joins_symm.mp hj2
            · exact joins_symm.mp hj1,
          le_rfl, ⟨2, by simp [D3, fin3Fun]⟩⟩
      | ⟨2, _⟩, ⟨1, _⟩ => exact ⟨[p₂, p₁], [f₂], rfl, by simp [h12.symm], List.nodup_singleton _, by simp [hp1, hp2], rfl, rfl,
          fun i hi => by
            have hi0 : i = 0 := by simp only [List.length_singleton] at hi; omega
            subst hi0; exact joins_symm.mp hj2,
          by simp, ⟨2, by simp [D3, fin3Fun]⟩⟩
      | ⟨2, _⟩, ⟨2, _⟩ => exact ⟨[p₂], [], rfl, List.nodup_singleton _, List.nodup_nil, by simp [hp2], rfl, rfl,
          fun _ hi => by simp at hi, by simp, ⟨2, rfl⟩⟩
    rcases hcase with ⟨ha0, ha2⟩ | ⟨ha0, ha1, ha2⟩
    · obtain ⟨e0, e1, he01, he0, he1⟩ := htwo_att (by omega : 2 ≤ att p₀)
      obtain ⟨e2, he2⟩ := Finset.card_pos.mp (by omega : 0 < att p₂)
      let idx3 : Fin 3 → Fin 3 := fin3Fun ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩
      let a3 : Fin 3 → Fin n := fun k => V3 (idx3 k)
      let f3 : Fin 3 → Fin m := fin3Fun e0 e1 e2
      let depth3 : Fin 3 → ℕ := fun k => D3 (idx3 k)
      have hf3_att : ∀ k, f3 k ∈ G.edgesBetween {a3 k} vs.toFinset := by
        intro k; match k with | ⟨0, _⟩ => exact he0 | ⟨1, _⟩ => exact he1 | ⟨2, _⟩ => exact he2
      have ha3_U : ∀ k, a3 k ∈ U := by
        intro k; match k with | ⟨0, _⟩ => exact hp0 | ⟨1, _⟩ => exact hp0 | ⟨2, _⟩ => exact hp2
      have hf3_inj : Function.Injective f3 := by
        intro p q hpq
        match p, q with
        | ⟨0, _⟩, ⟨0, _⟩ => rfl
        | ⟨0, _⟩, ⟨1, _⟩ => exact absurd hpq he01
        | ⟨0, _⟩, ⟨2, _⟩ => dsimp only [f3, fin3Fun] at hpq; exact absurd (hpq ▸ he0) (Finset.disjoint_right.mp (hatt_disj hp0 hp2 h02) he2)
        | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hpq.symm he01
        | ⟨1, _⟩, ⟨1, _⟩ => rfl
        | ⟨1, _⟩, ⟨2, _⟩ => dsimp only [f3, fin3Fun] at hpq; exact absurd (hpq ▸ he1) (Finset.disjoint_right.mp (hatt_disj hp0 hp2 h02) he2)
        | ⟨2, _⟩, ⟨0, _⟩ => dsimp only [f3, fin3Fun] at hpq; exact absurd (hpq.symm ▸ he0) (Finset.disjoint_right.mp (hatt_disj hp0 hp2 h02) he2)
        | ⟨2, _⟩, ⟨1, _⟩ => dsimp only [f3, fin3Fun] at hpq; exact absurd (hpq.symm ▸ he1) (Finset.disjoint_right.mp (hatt_disj hp0 hp2 h02) he2)
        | ⟨2, _⟩, ⟨2, _⟩ => rfl
      let pos3 : Fin 3 → Fin vs.length := fun k => (hpos_of_att (a3 k) (f3 k) (hf3_att k)).choose
      have hpos3_jo : ∀ k, G.joins (f3 k) (vs.get (pos3 k)) (a3 k) := fun k => (hpos_of_att (a3 k) (f3 k) (hf3_att k)).choose_spec
      have hpos3_inj : Function.Injective pos3 := fun p q hpq =>
        hf3_inj (hpos_inj_U (ha3_U p) (ha3_U q) (hf3_att p) (hf3_att q) (hpos3_jo p) (hpos3_jo q) hpq)
      exact three_close_attachments_impossible hcyc hvsW hUW hdisj hshort 2 (by omega)
        a3 f3 pos3 depth3 hpos3_inj hf3_inj hpos3_jo (fun p q _ => htree_path (idx3 p) (idx3 q))
    · obtain ⟨e0, he0⟩ := Finset.card_pos.mp (by omega : 0 < att p₀)
      obtain ⟨e1, he1⟩ := Finset.card_pos.mp (by omega : 0 < att p₁)
      obtain ⟨e2, he2⟩ := Finset.card_pos.mp (by omega : 0 < att p₂)
      let f3 : Fin 3 → Fin m := fin3Fun e0 e1 e2
      have hf3_att : ∀ k, f3 k ∈ G.edgesBetween {V3 k} vs.toFinset := by
        intro k; match k with | ⟨0, _⟩ => exact he0 | ⟨1, _⟩ => exact he1 | ⟨2, _⟩ => exact he2
      have ha3_U : ∀ k, V3 k ∈ U := by
        intro k; match k with | ⟨0, _⟩ => exact hp0 | ⟨1, _⟩ => exact hp1 | ⟨2, _⟩ => exact hp2
      have hf3_inj : Function.Injective f3 := by
        intro p q hpq
        match p, q with
        | ⟨0, _⟩, ⟨0, _⟩ => rfl
        | ⟨0, _⟩, ⟨1, _⟩ => dsimp only [f3, fin3Fun] at hpq; exact absurd (hpq ▸ he0) (Finset.disjoint_right.mp (hatt_disj hp0 hp1 h01) he1)
        | ⟨0, _⟩, ⟨2, _⟩ => dsimp only [f3, fin3Fun] at hpq; exact absurd (hpq ▸ he0) (Finset.disjoint_right.mp (hatt_disj hp0 hp2 h02) he2)
        | ⟨1, _⟩, ⟨0, _⟩ => dsimp only [f3, fin3Fun] at hpq; exact absurd (hpq.symm ▸ he0) (Finset.disjoint_right.mp (hatt_disj hp0 hp1 h01) he1)
        | ⟨1, _⟩, ⟨1, _⟩ => rfl
        | ⟨1, _⟩, ⟨2, _⟩ => dsimp only [f3, fin3Fun] at hpq; exact absurd (hpq ▸ he1) (Finset.disjoint_right.mp (hatt_disj hp1 hp2 h12) he2)
        | ⟨2, _⟩, ⟨0, _⟩ => dsimp only [f3, fin3Fun] at hpq; exact absurd (hpq.symm ▸ he0) (Finset.disjoint_right.mp (hatt_disj hp0 hp2 h02) he2)
        | ⟨2, _⟩, ⟨1, _⟩ => dsimp only [f3, fin3Fun] at hpq; exact absurd (hpq.symm ▸ he1) (Finset.disjoint_right.mp (hatt_disj hp1 hp2 h12) he2)
        | ⟨2, _⟩, ⟨2, _⟩ => rfl
      let pos3 : Fin 3 → Fin vs.length := fun k => (hpos_of_att (V3 k) (f3 k) (hf3_att k)).choose
      have hpos3_jo : ∀ k, G.joins (f3 k) (vs.get (pos3 k)) (V3 k) := fun k => (hpos_of_att (V3 k) (f3 k) (hf3_att k)).choose_spec
      have hpos3_inj : Function.Injective pos3 := fun p q hpq =>
        hf3_inj (hpos_inj_U (ha3_U p) (ha3_U q) (hf3_att p) (hf3_att q) (hpos3_jo p) (hpos3_jo q) hpq)
      exact three_close_attachments_impossible hcyc hvsW hUW hdisj hshort 2 (by omega)
        V3 f3 pos3 D3 hpos3_inj hf3_inj hpos3_jo (fun p q _ => htree_path p q)
  exact ⟨h1, h2, h3, h4⟩

/-- Unified 20-line tree degree-sum contradiction (kills BOTH Case A: `G[U]` is a tree, AND
Case B: hanging tree `D_c` of order `≥ 2`!):
If `S ⊆ U` has `|S| ≥ 2`, `|E(S)| = |S| - 1`, every `z ∈ S` has `deg_S(z) ≥ 1`, every `z ∈ S \ {r0}`
satisfies `deg_S(z) + att(z) = 3`, `r0 ∈ S` satisfies `deg_S(r0) + att(r0) ≥ 2`, `att(z) ≤ 2` on `S`,
at most one `z ∈ S` has `att(z) = 2`, and no adjacent pair in `S` has `att = 2` and `att ≥ 1`,
then `False`! -/
lemma tree_with_one_exception_impossible {G : Multigraph n m}
    (S : Finset (Fin n)) (r0 : Fin n) (hr0 : r0 ∈ S)
    (hS2 : 2 ≤ S.card)
    (hES : (G.internalEdges S).card = S.card - 1)
    (hdeg_pos : ∀ z ∈ S, 1 ≤ (G.incEdges z ∩ G.internalEdges S).card)
    (att : Fin n → ℕ)
    (hsum_other : ∀ z ∈ S, z ≠ r0 → (G.incEdges z ∩ G.internalEdges S).card + att z = 3)
    (hsum_r0 : 2 ≤ (G.incEdges r0 ∩ G.internalEdges S).card + att r0)
    (hatt_le2 : ∀ z ∈ S, att z ≤ 2)
    (hatt_uniq : ∀ v₁ ∈ S, ∀ v₂ ∈ S, att v₁ = 2 → att v₂ = 2 → v₁ = v₂)
    (hno_adj : ∀ w ∈ S, ∀ y ∈ S, ∀ f, G.joins f w y → att w = 2 → 1 ≤ att y → False) :
    False := by
  -- Handshaking in `G[S]`: `∑_{z ∈ S} deg_S(z) = 2 |E(S)| = 2 |S| - 2`!
  have hhand : ∑ z ∈ S, (G.incEdges z ∩ G.internalEdges S).card = 2 * (G.internalEdges S).card := by
    have h := induced_deg_sum_with_bd G S S Finset.Subset.rfl
    have hcut : G.inducedCut S S = ∅ := by
      ext e; simp only [Multigraph.inducedCut, Multigraph.bd, Multigraph.internalEdges,
        Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, h3, h4⟩ <;> [exact h2 h4; exact h2 h3]
    rw [hcut, Finset.card_empty, add_zero] at h; exact h
  -- Lower bound on `∑_{z ∈ S} (deg_S(z) + att(z))`:
  have htot : 3 * S.card - 1 ≤ ∑ z ∈ S, ((G.incEdges z ∩ G.internalEdges S).card + att z) := by
    rw [← Finset.add_sum_erase S _ hr0]
    have hrest : ∑ z ∈ S.erase r0, ((G.incEdges z ∩ G.internalEdges S).card + att z) = 3 * (S.card - 1) := by
      calc ∑ z ∈ S.erase r0, ((G.incEdges z ∩ G.internalEdges S).card + att z)
          = ∑ _z ∈ S.erase r0, 3 := Finset.sum_congr rfl fun z hz => hsum_other z (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz)
        _ = 3 * (S.erase r0).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = 3 * (S.card - 1) := by rw [Finset.card_erase_of_mem hr0]
    rw [hrest]; omega
  -- Hence `∑_{z ∈ S} att z ≥ |S| + 1`!
  have hatt_sum : S.card + 1 ≤ ∑ z ∈ S, att z := by
    rw [Finset.sum_add_distrib, hhand, hES] at htot; omega
  -- Therefore some `w ∈ S` has `att w = 2`!
  have hex_w : ∃ w ∈ S, att w = 2 := by
    by_contra hno
    push Not at hno
    have hle : ∑ z ∈ S, att z ≤ S.card := by
      calc ∑ z ∈ S, att z ≤ ∑ _z ∈ S, 1 := Finset.sum_le_sum fun z hz => by have := hatt_le2 z hz; have := hno z hz; omega
        _ = S.card := by simp
    omega
  obtain ⟨w, hwS, haw2⟩ := hex_w
  -- Every `y ∈ S.erase w` has `att y ≤ 1`, yet `∑_{y ∈ S.erase w} att y ≥ |S| - 1 = |S.erase w|`, so `att y = 1` for ALL `y ∈ S.erase w`!
  have hall_1 : ∀ y ∈ S.erase w, att y = 1 := by
    intro y hy
    have hyS : y ∈ S := Finset.mem_of_mem_erase hy
    have hne : y ≠ w := Finset.ne_of_mem_erase hy
    have hle1 : ∀ z ∈ S.erase w, att z ≤ 1 := fun z hz => by
      have h1 := hatt_le2 z (Finset.mem_of_mem_erase hz)
      have h2 : att z ≠ 2 := fun h2' => Finset.ne_of_mem_erase hz (hatt_uniq z (Finset.mem_of_mem_erase hz) w hwS h2' haw2)
      omega
    have hsum_er : (S.erase w).card ≤ ∑ z ∈ S.erase w, att z := by
      have hsplit := Finset.add_sum_erase S att hwS
      rw [haw2] at hsplit; rw [Finset.card_erase_of_mem hwS]; omega
    by_contra hne1
    have hy0 : att y = 0 := by have := hle1 y hy; omega
    have hlt : ∑ z ∈ S.erase w, att z < (S.erase w).card := by
      rw [← Finset.add_sum_erase (S.erase w) att hy, hy0, zero_add]
      calc ∑ z ∈ (S.erase w).erase y, att z
          ≤ ∑ _z ∈ (S.erase w).erase y, 1 := Finset.sum_le_sum fun z hz => hle1 z (Finset.mem_of_mem_erase hz)
        _ = ((S.erase w).erase y).card := by simp
        _ < (S.erase w).card := by rw [Finset.card_erase_of_mem hy]; have := Finset.card_pos.mpr ⟨y, hy⟩; omega
    omega
  -- Pick ANY incident edge of `w` in `G[S]` -> neighbor `y ∈ S.erase w` has `att y = 1`, contradicting `hno_adj`!
  obtain ⟨f, hf⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hdeg_pos w hwS))
  have hf_inc := (Finset.mem_filter.mp (Finset.mem_inter.mp hf).1).2
  have ⟨huS, hvS⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hf).2).2
  rcases hf_inc with huw | hvw
  · have hne : G.v f ≠ w := fun h => G.loopless f (huw.trans h.symm)
    exact hno_adj w hwS (G.v f) hvS f (Or.inl ⟨huw, rfl⟩) haw2
      (by rw [hall_1 (G.v f) (Finset.mem_erase.mpr ⟨hne, hvS⟩)])
  · have hne : G.u f ≠ w := fun h => G.loopless f (h.trans hvw.symm)
    exact hno_adj w hwS (G.u f) huS f (Or.inr ⟨rfl, hvw⟩) haw2
      (by rw [hall_1 (G.u f) (Finset.mem_erase.mpr ⟨hne, huS⟩)])

/-- Factored helper for `lem_one_exterior_edge`: a hanging `T`-subtree `D_c` attached to `v` via
tree edge `f3` (`T.parentV c = v`, `T.parentE c = some f3`) that contains no nontree edges and
has `extV = 0` on all of `D_c` MUST be a singleton `{c}` with `att c = 2`! -/
private lemma hanging_subtree_singleton_att2 {G : Multigraph n m}
    {U : Finset (Fin n)} {v_root : Fin n} {r : ℕ} (T : BFSTree G U v_root r)
    (att extV : Fin n → ℕ)
    (hdeg_part : ∀ z ∈ U, (G.incEdges z ∩ G.internalEdges U).card + att z + extV z = 3)
    (hext_other : ∀ z ∈ U, z ≠ v_root → extV z = 0)
    (hatt_le2 : ∀ z ∈ U, att z ≤ 2)
    (hatt_uniq : ∀ v₁ ∈ U, ∀ v₂ ∈ U, att v₁ = 2 → att v₂ = 2 → v₁ = v₂)
    (hno_adj : ∀ w ∈ U, ∀ y ∈ U, ∀ f, G.joins f w y → att w = 2 → 1 ≤ att y → False)
    {v c : Fin n} {f3 : Fin m} (hcU : c ∈ U)
    (hpc : T.parentV c = v) (hpe_c : T.parentE c = some f3) (hdc : T.dist c = T.dist v + 1)
    (hjo_vc : G.joins f3 v c) (hf3_U : f3 ∈ G.internalEdges U)
    (Dc : Finset (Fin n)) (hDc_sub : Dc ⊆ U)
    (hsub_dist : ∀ w ∈ Dc, T.dist c ≤ T.dist w)
    (hsub_self : c ∈ Dc)
    (hsub_parent : ∀ w ∈ Dc, w ≠ c → T.parentV w ∈ Dc)
    (hsub_child : ∀ w ∈ U, w ≠ v_root → T.parentV w ∈ Dc → w ∈ Dc)
    (hDc_in_T : ∀ w ∈ Dc, ∀ g ∈ G.internalEdges U, G.incVertex g w → g ∈ T.edges) :
    att c = 2 := by
  classical
  have hDc_ext0 : ∀ z ∈ Dc, extV z = 0 := fun z hz => by
    have hdge := hsub_dist z hz
    exact hext_other z (hDc_sub hz) (fun h => by rw [h, T.hdist_x] at hdge; omega)
  have hDc_deg : ∀ z ∈ Dc,
      (z ≠ c → (G.incEdges z ∩ G.internalEdges Dc).card + att z = 3) ∧
      (z = c → (G.incEdges z ∩ G.internalEdges Dc).card + att z = 2) := by
    intro z hz
    have hzU : z ∈ U := hDc_sub hz
    have hsub_int : G.incEdges z ∩ G.internalEdges Dc ⊆ G.incEdges z ∩ G.internalEdges U := fun e he => by
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp he).2).2
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp he).1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDc_sub h1, hDc_sub h2⟩⟩
    have hdiff_sub : (G.incEdges z ∩ G.internalEdges U) \ (G.incEdges z ∩ G.internalEdges Dc) ⊆
        if z = c then {f3} else ∅ := by
      intro g hg
      have hg_inc := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hg).1).1).2
      have hgU := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hg).1).2
      have hg_nD : g ∉ G.internalEdges Dc := fun hm =>
        (Finset.mem_sdiff.mp hg).2 (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hg).1).1, hm⟩)
      have hgT := hDc_in_T z hz g hgU hg_inc
      let y := if G.u g = z then G.v g else G.u g
      have hjo_zy : G.joins g z y := by
        rcases hg_inc with h | h
        · simp only [y, h, ↓reduceIte]; exact Or.inl ⟨h, rfl⟩
        · have hne : G.u g ≠ z := fun hu => G.loopless g (hu.trans h.symm)
          simp only [y, hne, ↓reduceIte]; exact Or.inr ⟨rfl, h⟩
      have hy_nD : y ∉ Dc := fun hyD => by
        apply hg_nD; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hjo_zy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1 ▸ hz, h2 ▸ hyD⟩
        · exact ⟨h1 ▸ hyD, h2 ▸ hz⟩
      rcases bfsTree_edge_parent_dichotomy T hgT hjo_zy with ⟨_, _, hpz, hpeg, _⟩ | ⟨hyx, hyU, hpy, _, _⟩
      · by_cases hzc : z = c
        · subst hzc; simp only [↓reduceIte, Finset.mem_singleton]
          exact Option.some.inj (hpeg.symm.trans hpe_c)
        · exact absurd (hpz ▸ hsub_parent z hz hzc) hy_nD
      · exact absurd (hsub_child y hyU hyx (hpy ▸ hz)) hy_nD
    have hsd := Finset.card_sdiff_add_card_eq_card hsub_int
    have hdp := hdeg_part z hzU; have he0 := hDc_ext0 z hz
    refine ⟨fun hzc => ?_, fun hzc => ?_⟩
    · have hemp : ((G.incEdges z ∩ G.internalEdges U) \ (G.incEdges z ∩ G.internalEdges Dc)).card = 0 := by
        have := Finset.card_le_card hdiff_sub; simp only [hzc, ↓reduceIte, Finset.card_empty] at this; omega
      omega
    · rw [hzc] at hsd hdp he0 hdiff_sub ⊢
      have hf3_in : f3 ∈ (G.incEdges c ∩ G.internalEdges U) \ (G.incEdges c ∩ G.internalEdges Dc) := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (joins_iff_inc_other.mp (joins_symm.mp hjo_vc)).1⟩, hf3_U⟩, fun hm => ?_⟩
        have ⟨huD, hvD⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hm).2).2
        have hv_inD : v ∈ Dc := by
          rcases hjo_vc with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact h1 ▸ huD
          · exact h2 ▸ hvD
        have := hsub_dist v hv_inD; omega
      have hcard1 : ((G.incEdges c ∩ G.internalEdges U) \ (G.incEdges c ∩ G.internalEdges Dc)).card = 1 := by
        have hle := Finset.card_le_card hdiff_sub; simp only [↓reduceIte, Finset.card_singleton] at hle
        have hpos := Finset.card_pos.mpr ⟨f3, hf3_in⟩; omega
      omega
  have hDc_card1 : Dc.card = 1 := by
    by_contra hne1
    have hDc2 : 2 ≤ Dc.card := by have := Finset.card_pos.mpr ⟨c, hsub_self⟩; omega
    have hEDc : (G.internalEdges Dc).card = Dc.card - 1 := by
      have hex_p : ∀ z ∈ Dc.erase c, ∃ g, T.parentE z = some g ∧ g ∈ G.internalEdges Dc := by
        intro z hz
        have hzD := Finset.mem_of_mem_erase hz; have hzc := Finset.ne_of_mem_erase hz
        have hzU := hDc_sub hzD
        have hzx : z ≠ v_root := fun h => by have := hsub_dist z hzD; rw [h, T.hdist_x] at this; omega
        obtain ⟨g, _, hpeg, _, _, hjo⟩ := T.hparent z hzU hzx
        have hpD := hsub_parent z hzD hzc
        refine ⟨g, hpeg, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rcases hjo with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1 ▸ hzD, h2 ▸ hpD⟩
        · exact ⟨h1 ▸ hpD, h2 ▸ hzD⟩
      let f_pe : Fin n → Fin m := fun z => if h : z ∈ Dc.erase c then (hex_p z h).choose else f3
      have himg_eq : (Dc.erase c).image f_pe = G.internalEdges Dc := by
        ext g; simp only [Finset.mem_image]
        constructor
        · rintro ⟨z, hz, rfl⟩; simp only [f_pe, hz, ↓reduceDIte]; exact (hex_p z hz).choose_spec.2
        · intro hgD
          have ⟨huD, hvD⟩ := (Finset.mem_filter.mp hgD).2
          have hgU : g ∈ G.internalEdges U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDc_sub huD, hDc_sub hvD⟩
          have hgT := hDc_in_T (G.u g) huD g hgU (Or.inl rfl)
          rcases bfsTree_edge_parent_dichotomy T hgT (Or.inl ⟨rfl, rfl⟩) with
            ⟨_, _, hpu, hpeu, _⟩ | ⟨_, _, hpv, hpev, _⟩
          · have hu_nec : G.u g ≠ c := fun h => by
              rw [h, hpc] at hpu; have := hsub_dist v (hpu ▸ hvD); omega
            have hu_er : G.u g ∈ Dc.erase c := Finset.mem_erase.mpr ⟨hu_nec, huD⟩
            exact ⟨G.u g, hu_er, by
              simp only [f_pe, hu_er, ↓reduceDIte]
              exact Option.some.inj ((hex_p (G.u g) hu_er).choose_spec.1.symm.trans hpeu)⟩
          · have hv_nec : G.v g ≠ c := fun h => by
              rw [h, hpc] at hpv; have := hsub_dist v (hpv ▸ huD); omega
            have hv_er : G.v g ∈ Dc.erase c := Finset.mem_erase.mpr ⟨hv_nec, hvD⟩
            exact ⟨G.v g, hv_er, by
              simp only [f_pe, hv_er, ↓reduceDIte]
              exact Option.some.inj ((hex_p (G.v g) hv_er).choose_spec.1.symm.trans hpev)⟩
      have hinj : Set.InjOn f_pe (Dc.erase c : Set (Fin n)) := by
        intro z₁ hz₁ z₂ hz₂ heq
        simp only [Finset.mem_coe] at hz₁ hz₂
        simp only [f_pe, hz₁, hz₂, ↓reduceDIte] at heq
        have h1 := (hex_p z₁ hz₁).choose_spec.1; have h2 := (hex_p z₂ hz₂).choose_spec.1
        rw [heq] at h1
        have hz1x : z₁ ≠ v_root := fun h => by have := hsub_dist z₁ (Finset.mem_of_mem_erase hz₁); rw [h, T.hdist_x] at this; omega
        have hz2x : z₂ ≠ v_root := fun h => by have := hsub_dist z₂ (Finset.mem_of_mem_erase hz₂); rw [h, T.hdist_x] at this; omega
        obtain ⟨_, _, hp1, _, hd1, hjo1⟩ := T.hparent z₁ (hDc_sub (Finset.mem_of_mem_erase hz₁)) hz1x
        obtain ⟨_, _, hp2, _, hd2, hjo2⟩ := T.hparent z₂ (hDc_sub (Finset.mem_of_mem_erase hz₂)) hz2x
        have he1 := Option.some.inj (hp1.symm.trans h1); have he2 := Option.some.inj (hp2.symm.trans h2)
        subst he1; rw [he2] at hjo2
        rcases hjo1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases hjo2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
        · exact a1.symm.trans a2
        · have h1' : z₁ = T.parentV z₂ := a1.symm.trans a2
          have h2' : T.parentV z₁ = z₂ := b1.symm.trans b2
          rw [h2', h1'] at hd1; omega
        · have h1' : T.parentV z₁ = z₂ := a1.symm.trans a2
          have h2' : z₁ = T.parentV z₂ := b1.symm.trans b2
          rw [h1', h2'] at hd1; omega
        · exact b1.symm.trans b2
      rw [← himg_eq, Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hsub_self]
    have hdeg_Dc_pos : ∀ z ∈ Dc, 1 ≤ (G.incEdges z ∩ G.internalEdges Dc).card := by
      intro z hz
      by_cases hzc : z = c
      · rw [hzc]
        have hne_er : (Dc.erase c).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hsub_self]; omega)
        obtain ⟨w0, hw0_er, hw0_min⟩ := Finset.exists_min_image (Dc.erase c) T.dist hne_er
        have hw0D := Finset.mem_of_mem_erase hw0_er; have hw0_ne := Finset.ne_of_mem_erase hw0_er
        have hw0x : w0 ≠ v_root := fun h => by have := hsub_dist w0 hw0D; rw [h, T.hdist_x] at this; omega
        obtain ⟨ew, _, _, _, hd, hjo⟩ := T.hparent w0 (hDc_sub hw0D) hw0x
        have hpD := hsub_parent w0 hw0D hw0_ne
        have hp_eq : T.parentV w0 = c := by
          by_contra hpne
          have := hw0_min (T.parentV w0) (Finset.mem_erase.mpr ⟨hpne, hpD⟩); omega
        rw [hp_eq] at hjo
        refine Finset.card_pos.mpr ⟨ew, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (joins_iff_inc_other.mp (joins_symm.mp hjo)).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩⟩
        rcases hjo with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1 ▸ hw0D, h2 ▸ hsub_self⟩
        · exact ⟨h1 ▸ hsub_self, h2 ▸ hw0D⟩
      · have hzx : z ≠ v_root := fun h => by have := hsub_dist z hz; rw [h, T.hdist_x] at this; omega
        obtain ⟨ez, _, _, _, _, hjo⟩ := T.hparent z (hDc_sub hz) hzx
        have hpD := hsub_parent z hz hzc
        refine Finset.card_pos.mpr ⟨ez, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (joins_iff_inc_other.mp hjo).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩⟩
        rcases hjo with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1 ▸ hz, h2 ▸ hpD⟩
        · exact ⟨h1 ▸ hpD, h2 ▸ hz⟩
    exact tree_with_one_exception_impossible Dc c hsub_self hDc2 hEDc hdeg_Dc_pos att
      (fun z hz hne => (hDc_deg z hz).1 hne)
      (by have := (hDc_deg c hsub_self).2 rfl; omega)
      (fun z hz => hatt_le2 z (hDc_sub hz))
      (fun v₁ h1 v₂ h2 => hatt_uniq v₁ (hDc_sub h1) v₂ (hDc_sub h2))
      (fun w hw y hy => hno_adj w (hDc_sub hw) y (hDc_sub hy))
  have hDc_eq : Dc = {c} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hsub_self, fun z hz => Finset.card_le_one.mp (le_of_eq hDc_card1) z hz c hsub_self⟩
  have hEDc0 : G.internalEdges Dc = ∅ := by
    rw [hDc_eq]; ext e; simp only [Multigraph.internalEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨h1, h2⟩; exact G.loopless e (h1.trans h2.symm)
  have h := (hDc_deg c hsub_self).2 rfl
  rw [hEDc0, Finset.inter_empty, Finset.card_empty, zero_add] at h
  exact h

/-- **Lemma 3 (`lem:one`, At most one exterior edge, lines 639–675)**:
Under the Section 2.3 hypotheses (`hcubic`, shortest simple even cycle `C = (vs, es)` of length `ℓ ≥ 10`
in simple, triangle-free `G[W]`, connected nonempty `U ⊆ W` disjoint from `C`, `4|E(U)| ≤ 5|U|`,
no simple even cycle of length `≤ 64` in `U`, `b ≤ 1` exterior edges, and irreducibility
`|δ U| ≤ 3 → |U| = 1`):
`U` MUST be a singleton with `t = 2` attachment edges to `C` and `b = 1` exterior edge! -/
theorem lem_one_exterior_edge {G : Multigraph n m} (hcubic : G.IsCubic)
    {W U : Finset (Fin n)} {vs : List (Fin n)} {es : List (Fin m)}
    (hcyc : G.IsSimpleEvenCycle vs es) (hL10 : 10 ≤ es.length)
    (hvsW : ∀ v ∈ vs, v ∈ W) (hUW : U ⊆ W) (hdisj : Disjoint U vs.toFinset)
    (hsimp : IsSimpleTriangleFreeOn G W)
    (hshort : HasNoShortEvenCycleOn G W (es.length - 1))
    (hU_ne : U.Nonempty)
    (hU_conn : ∀ a ∈ U, ∀ c ∈ U, G.Reachable ∅ U a c)
    (hU_dens : 4 * (G.internalEdges U).card ≤ 5 * U.card)
    (hU_no64 : HasNoShortEvenCycleOn G U 64)
    (hb : (G.bd U \ G.edgesBetween U vs.toFinset).card ≤ 1)
    (hU_cut3 : (G.bd U).card ≤ 3 → U.card = 1) :
    U.card = 1 ∧ (G.edgesBetween U vs.toFinset).card = 2 ∧
    (G.bd U \ G.edgesBetween U vs.toFinset).card = 1 := by
  classical
  let attE := G.edgesBetween U vs.toFinset
  let extE := G.bd U \ attE
  have hb' : extE.card ≤ 1 := hb
  have hatt_sub_bd : attE ⊆ G.bd U := by
    intro e he; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases (Finset.mem_filter.mp he).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, Finset.disjoint_right.mp hdisj h2⟩
    · exact Or.inr ⟨h1, Finset.disjoint_right.mp hdisj h2⟩
  have hbd_split : extE.card + attE.card = (G.bd U).card := Finset.card_sdiff_add_card_eq_card hatt_sub_bd
  obtain ⟨hatt_le2, hatt_uniq, hno_adj, hno_path2⟩ :=
    small_dist_attachments_impossible hcubic hcyc hL10 hvsW hUW hdisj hsimp hshort
  have hfinish_singleton : U.card = 1 → U.card = 1 ∧ attE.card = 2 ∧ extE.card = 1 := by
    intro hU1
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hU1
    have hint0 : (G.internalEdges U).card = 0 := by
      rw [hu_eq]
      refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun e he => ?_)
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp he).2
      exact G.loopless e ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)
    have hdeg_eq := (attachment_density_bound hcubic U vs.toFinset hdisj hU_dens).1
    change 3 * U.card = 2 * (G.internalEdges U).card + attE.card + extE.card at hdeg_eq
    have hle2 : attE.card ≤ 2 := by
      have huU : u ∈ U := hu_eq ▸ Finset.mem_singleton_self u
      have h1 := hatt_le2 u huU
      dsimp only at h1; rw [← hu_eq] at h1; exact h1
    exact ⟨hU1, by omega, by omega⟩
  -- Case 0: `32 ≤ es.length` -> `t ≤ 2` by `large_cycle_at_most_two_attachments`, so `|bd U| ≤ 3`, so `U.card = 1`!
  by_cases hL32 : 32 ≤ es.length
  · have ht2 : attE.card ≤ 2 :=
      large_cycle_at_most_two_attachments hcubic hcyc hL32 hvsW hUW hdisj hshort hU_ne hU_conn hU_dens (by omega)
    exact hfinish_singleton (hU_cut3 (by omega))
  -- Now `10 ≤ es.length < 32`!
  by_cases hU1 : U.card = 1
  · exact hfinish_singleton hU1
  exfalso
  have hU_ge2 : 2 ≤ U.card := by have := Finset.card_pos.mpr hU_ne; omega
  have ht_le_L : attE.card ≤ es.length := (attachment_ends_distinct hcubic hcyc.1 U hdisj).2
  have hU_le64 : U.card ≤ 64 := by
    have hU_le := (attachment_density_bound hcubic U vs.toFinset hdisj hU_dens).2
    change U.card ≤ 2 * (attE.card + extE.card) at hU_le; omega
  have hU_noEven : HasNoShortEvenCycleOn G U U.card := fun vs' es' hv' hcy' => by
    have := hU_no64 vs' es' hv' hcy'; omega
  have hU_simp : IsSimpleTriangleFreeOn G U := by
    have hint_sub : G.internalEdges U ⊆ G.internalEdges W := fun e he => by
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp he).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUW h1, hUW h2⟩
    exact ⟨fun e₁ h1 e₂ h2 hj => hsimp.1 e₁ (hint_sub h1) e₂ (hint_sub h2) hj,
      fun e₁ h1 e₂ h2 e₃ h3 => hsimp.2 e₁ (hint_sub h1) e₂ (hint_sub h2) e₃ (hint_sub h3)⟩
  have hU_sub3 : ∀ v ∈ U, (G.incEdges v ∩ G.internalEdges U).card ≤ 3 := fun v _ =>
    (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq (hcubic v))
  let att : Fin n → ℕ := fun v => (G.edgesBetween {v} vs.toFinset).card
  let extV : Fin n → ℕ := fun v => (G.incEdges v ∩ extE).card
  have hdeg_part : ∀ v ∈ U, (G.incEdges v ∩ G.internalEdges U).card + att v + extV v = 3 := by
    intro v hv
    have h1 : G.edgesBetween {v} vs.toFinset = G.incEdges v ∩ attE := by
      ext e; rw [Finset.mem_inter]
      constructor
      · intro he
        rcases (Finset.mem_filter.mp he).2 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · have hu : G.u e = v := Finset.mem_singleton.mp h1'
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hu⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hu ▸ hv, h2'⟩⟩⟩
        · have hv' : G.v e = v := Finset.mem_singleton.mp h1'
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hv'⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hv' ▸ hv, h2'⟩⟩⟩
      · rintro ⟨hinc, hatt⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases (Finset.mem_filter.mp hinc).2 with hu | hv' <;>
        rcases (Finset.mem_filter.mp hatt).2 with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inl ⟨Finset.mem_singleton.mpr hu, h2⟩
        · exact absurd hv (Finset.disjoint_right.mp hdisj (hu ▸ h2))
        · exact absurd hv (Finset.disjoint_right.mp hdisj (hv' ▸ h2))
        · exact Or.inr ⟨Finset.mem_singleton.mpr hv', h2⟩
    have hunion : G.incEdges v = (G.incEdges v ∩ G.internalEdges U) ∪ (G.incEdges v ∩ attE) ∪ (G.incEdges v ∩ extE) := by
      ext e; simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro he
        by_cases hin : e ∈ G.internalEdges U
        · exact Or.inl (Or.inl ⟨he, hin⟩)
        · have hbd : e ∈ G.bd U := by
            have hinc := (Finset.mem_filter.mp he).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases hinc with h | h
            · exact Or.inl ⟨h ▸ hv, fun hv' => hin (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hv, hv'⟩)⟩
            · exact Or.inr ⟨h ▸ hv, fun hu' => hin (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu', h ▸ hv⟩)⟩
          by_cases ha : e ∈ attE
          · exact Or.inl (Or.inr ⟨he, ha⟩)
          · exact Or.inr ⟨he, Finset.mem_sdiff.mpr ⟨hbd, ha⟩⟩
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hd1 : Disjoint (G.incEdges v ∩ G.internalEdges U) (G.incEdges v ∩ attE) := by
      rw [Finset.disjoint_left]; intro e h1a h2a
      have hbd := hatt_sub_bd (Finset.mem_inter.mp h2a).2
      have ⟨hu, hv'⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp h1a).2).2
      rcases (Finset.mem_filter.mp hbd).2 with ⟨_, h⟩ | ⟨_, h⟩
      · exact h hv'
      · exact h hu
    have hd2 : Disjoint ((G.incEdges v ∩ G.internalEdges U) ∪ (G.incEdges v ∩ attE)) (G.incEdges v ∩ extE) := by
      rw [Finset.disjoint_left]; intro e h1a h2a
      have hext := Finset.mem_sdiff.mp (Finset.mem_inter.mp h2a).2
      rcases Finset.mem_union.mp h1a with h1b | h1c
      · have ⟨hu, hv'⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp h1b).2).2
        rcases (Finset.mem_filter.mp hext.1).2 with ⟨_, h⟩ | ⟨_, h⟩
        · exact h hv'
        · exact h hu
      · exact hext.2 (Finset.mem_inter.mp h1c).2
    have hc := congrArg Finset.card hunion
    have hdeg3v : (G.incEdges v).card = 3 := hcubic v
    dsimp only [att, extV]
    rw [hdeg3v, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, ← h1] at hc
    exact hc.symm
  have hroot_ex : ∃ v_root ∈ U, (∀ v ∈ U, v ≠ v_root → extV v = 0) ∧ extV v_root ≤ 1 := by
    by_cases he : extE = ∅
    · obtain ⟨v0, hv0⟩ := hU_ne
      exact ⟨v0, hv0, fun v _ _ => by simp [extV, he], by simp [extV, he]⟩
    · obtain ⟨e0, he0⟩ := Finset.nonempty_iff_ne_empty.mpr he
      have hext_eq : extE = {e0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨he0, fun e' he' => Finset.card_le_one.mp hb e' he' e0 he0⟩
      have hbd0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp he0).1).2
      rcases hbd0 with ⟨huU, hv_nU⟩ | ⟨hvU, hu_nU⟩
      · refine ⟨G.u e0, huU, fun v hv hne => ?_, by dsimp only [extV]; rw [hext_eq]; exact (Finset.card_le_card Finset.inter_subset_right).trans (by simp)⟩
        refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun e he' => ?_)
        have hee0 : e = e0 := Finset.mem_singleton.mp (hext_eq ▸ (Finset.mem_inter.mp he').2)
        subst hee0; rcases (Finset.mem_filter.mp (Finset.mem_inter.mp he').1).2 with h | h
        · exact hne h.symm
        · exact hv_nU (h ▸ hv)
      · refine ⟨G.v e0, hvU, fun v hv hne => ?_, by dsimp only [extV]; rw [hext_eq]; exact (Finset.card_le_card Finset.inter_subset_right).trans (by simp)⟩
        refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun e he' => ?_)
        have hee0 : e = e0 := Finset.mem_singleton.mp (hext_eq ▸ (Finset.mem_inter.mp he').2)
        subst hee0; rcases (Finset.mem_filter.mp (Finset.mem_inter.mp he').1).2 with h | h
        · exact hu_nU (h ▸ hv)
        · exact hne h.symm
  obtain ⟨v_root, hv_root, hext_other, hext_root⟩ := hroot_ex
  have hball_eq : G.bfsBall ∅ U U.card {v_root} = U := connected_bfsBall_eq hv_root hU_conn
  obtain ⟨T⟩ := bfsTree_exists G U U.card v_root hv_root
  rw [hball_eq] at T
  let nonTree := G.internalEdges U \ T.edges
  obtain ⟨vsF, esF, lca, hF_spec, hF_disj, _, hEU_eq⟩ :=
    bfsTree_fundamental_cycles_odd_disjoint hball_eq T hU_sub3 hU_simp hU_noEven
  have hdeg_U_pos : ∀ z ∈ U, 1 ≤ (G.incEdges z ∩ G.internalEdges U).card := by
    intro z hz
    by_cases hzr : z = v_root
    · rw [hzr]
      have hne_er : (U.erase v_root).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv_root]; omega)
      obtain ⟨w0, hw0_er, hw0_min⟩ := Finset.exists_min_image (U.erase v_root) T.dist hne_er
      have hw0U := Finset.mem_of_mem_erase hw0_er; have hw0_ne := Finset.ne_of_mem_erase hw0_er
      obtain ⟨ew, hewT, _, hpU, hd, hjo⟩ := T.hparent w0 hw0U hw0_ne
      have hp_eq : T.parentV w0 = v_root := by
        by_contra hpne
        have := hw0_min (T.parentV w0) (Finset.mem_erase.mpr ⟨hpne, hpU⟩); omega
      rw [hp_eq] at hjo
      exact Finset.card_pos.mpr ⟨ew, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (joins_iff_inc_other.mp (joins_symm.mp hjo)).1⟩, T.hedges_sub hewT⟩⟩
    · obtain ⟨ez, hezT, _, _, _, hjo⟩ := T.hparent z hz hzr
      exact Finset.card_pos.mpr ⟨ez, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (joins_iff_inc_other.mp hjo).1⟩, T.hedges_sub hezT⟩⟩
  -- **Case A**: `nonTree = ∅` (`G[U]` is a tree!) -> immediate contradiction by `tree_with_one_exception_impossible`!
  by_cases hnt0 : nonTree = ∅
  · have hEU_tree : (G.internalEdges U).card = U.card - 1 := by
      change (G.internalEdges U).card = (U.card - 1) + nonTree.card at hEU_eq
      rw [hnt0, Finset.card_empty, add_zero] at hEU_eq; exact hEU_eq
    exact tree_with_one_exception_impossible U v_root hv_root hU_ge2 hEU_tree hdeg_U_pos att
      (fun z hz hne => by have := hdeg_part z hz; have := hext_other z hz hne; omega)
      (by have := hdeg_part v_root hv_root; omega)
      hatt_le2 hatt_uniq hno_adj
  -- **Case B**: `nonTree.Nonempty` -> pick `e* ∈ nonTree` maximizing `T.dist (lca e he)`!
  have hnt_ne : nonTree.Nonempty := Finset.nonempty_iff_ne_empty.mpr hnt0
  obtain ⟨⟨e_star, he_star⟩, _, hmax_lca⟩ := Finset.exists_max_image nonTree.attach
    (fun e => T.dist (lca e.val e.property)) (Finset.attach_nonempty_iff.mpr hnt_ne)
  let vsK := vsF e_star he_star
  let esK := esF e_star he_star
  let aK := lca e_star he_star
  obtain ⟨hK_cyc, _, hK_ge5, hK_inU, _, _, haK_mem, haK_spec⟩ := hF_spec e_star he_star
  let subTree (c : Fin n) : Finset (Fin n) := U.filter fun w => c ∈ (T.rootWalk (T.dist w) w).1
  have hsub_dist : ∀ c ∈ U, ∀ w ∈ subTree c, T.dist c ≤ T.dist w := by
    intro c _ w hw
    have hwU := (Finset.mem_filter.mp hw).1; have hcm := (Finset.mem_filter.mp hw).2
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hcm
    have hsp := T.rootWalk_spec (T.dist w) w hwU rfl
    by_cases hlt : idx.val < T.dist w
    · have := hsp.2.2.2.2.2.1 idx.val hlt; rw [hidx] at this; omega
    · have hl : idx.val = T.dist w := by omega
      have hce : c = v_root := hidx.symm.trans ((congrArg (T.rootWalk (T.dist w) w).1.get (Fin.ext hl)).trans hsp.2.2.2.1)
      rw [hce, T.hdist_x]; exact Nat.zero_le _
  have hsub_self : ∀ c ∈ U, c ∈ subTree c := fun c hc => Finset.mem_filter.mpr ⟨hc, by
    have hsp := T.rootWalk_spec (T.dist c) c hc rfl
    have hm := List.get_mem (T.rootWalk (T.dist c) c).1 ⟨0, by omega⟩; rwa [hsp.2.2.1] at hm⟩
  have hsub_parent : ∀ c ∈ U, ∀ w ∈ subTree c, w ≠ c → T.parentV w ∈ subTree c := by
    intro c hc w hw hne
    have hwU := (Finset.mem_filter.mp hw).1; have hcm := (Finset.mem_filter.mp hw).2
    have hdw_pos : 0 < T.dist w := by
      have hdge := hsub_dist c hc w hw
      by_cases hdc0 : T.dist c = 0
      · have hcr : c = v_root := by
          by_contra hcr'
          have := (T.hparent c hc hcr').choose_spec.2.2.2.1; omega
        by_contra hdw0
        have hwr : w = v_root := by
          by_contra hwr'
          have := (T.hparent w hwU hwr').choose_spec.2.2.2.1; omega
        exact hne (hwr.trans hcr.symm)
      · omega
    have hwx : w ≠ v_root := fun h => by rw [h, T.hdist_x] at hdw_pos; omega
    obtain ⟨_, _, hpe, hpU, hdp, _⟩ := T.hparent w hwU hwx
    have hrc : (T.rootWalk (T.dist w) w).1 = w :: (T.rootWalk (T.dist (T.parentV w)) (T.parentV w)).1 := by
      conv_lhs => rw [show T.dist w = T.dist (T.parentV w) + 1 by omega]
      dsimp only [BFSTree.rootWalk]; rw [hpe]
    rw [hrc, List.mem_cons] at hcm
    exact Finset.mem_filter.mpr ⟨hpU, hcm.resolve_left (Ne.symm hne)⟩
  have hsub_child : ∀ c ∈ U, ∀ w ∈ U, w ≠ v_root → T.parentV w ∈ subTree c → w ∈ subTree c := by
    intro c _ w hwU hwx hp_in
    obtain ⟨_, _, hpe, _, hdp, _⟩ := T.hparent w hwU hwx
    have hrc : (T.rootWalk (T.dist w) w).1 = w :: (T.rootWalk (T.dist (T.parentV w)) (T.parentV w)).1 := by
      conv_lhs => rw [show T.dist w = T.dist (T.parentV w) + 1 by omega]
      dsimp only [BFSTree.rootWalk]; rw [hpe]
    exact Finset.mem_filter.mpr ⟨hwU, by rw [hrc]; exact List.mem_cons_of_mem w (Finset.mem_filter.mp hp_in).2⟩
  -- For every `v ∈ vsK \ {aK}`, either `att v = 1` OR `v` has a hanging singleton leaf `c ∉ vsK` with `att c = 2`!
  have hv_dichotomy : ∀ v ∈ vsK, v ≠ aK →
      att v = 1 ∨ ∃ c ∈ U, c ∉ vsK ∧ (∃ f, G.joins f v c) ∧ att c = 2 := by
    intro v hvK hne_a
    obtain ⟨hd_gt, hv_nx, _, fp, hpe_v, hfp_K⟩ := haK_spec v hvK hne_a
    have hvU : v ∈ U := hK_inU v hvK
    have hv_ext0 : extV v = 0 := hext_other v hvU hv_nx
    obtain ⟨hK_card2, hK_subU⟩ := cycle_vertex_incEdges_card_two hK_cyc (by omega) hK_inU hvK
    have hdeg_ge2 : 2 ≤ (G.incEdges v ∩ G.internalEdges U).card := by
      rw [← hK_card2]
      exact Finset.card_le_card fun f hf =>
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hf).2, hK_subU (Finset.mem_inter.mp hf).1⟩
    by_cases hdeg2 : (G.incEdges v ∩ G.internalEdges U).card = 2
    · left; have := hdeg_part v hvU; omega
    · right
      have hdeg3 : (G.incEdges v ∩ G.internalEdges U).card = 3 := by have := hdeg_part v hvU; omega
      have hthird_pos : 0 < ((G.incEdges v ∩ G.internalEdges U) \ esK.toFinset).card := by
        have hsd := Finset.card_sdiff_add_card_inter (G.incEdges v ∩ G.internalEdges U) esK.toFinset
        have hle : ((G.incEdges v ∩ G.internalEdges U) ∩ esK.toFinset).card ≤ (esK.toFinset ∩ G.incEdges v).card :=
          Finset.card_le_card fun f hf => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hf).2, (Finset.mem_inter.mp (Finset.mem_inter.mp hf).1).1⟩
        change (esK.toFinset ∩ G.incEdges v).card = 2 at hK_card2
        omega
      obtain ⟨f3, hf3⟩ := Finset.card_pos.mp hthird_pos
      have hf3_inc := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hf3).1).1).2
      have hf3_U := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hf3).1).2
      have hf3_nK : f3 ∉ esK := fun hm => (Finset.mem_sdiff.mp hf3).2 (List.mem_toFinset.mpr hm)
      have hf3_T : f3 ∈ T.edges := by
        by_contra hnt3
        have hf3_nt : f3 ∈ nonTree := Finset.mem_sdiff.mpr ⟨hf3_U, hnt3⟩
        have hne_f3 : f3 ≠ e_star := fun heq => hf3_nK (heq ▸ (hF_spec e_star he_star).2.2.2.2.1)
        obtain ⟨hcyc3, _, _, _, hf3_mem3, _, _, _⟩ := hF_spec f3 hf3_nt
        obtain ⟨idx3, hidx3⟩ := List.mem_iff_get.mp hf3_mem3
        have hj3 := hcyc3.2.2.2.2 idx3.val (by have := hcyc3.2.1; have := idx3.isLt; omega) idx3.isLt
        rw [hidx3] at hj3
        have hv_in3 : v ∈ vsF f3 hf3_nt := by
          rcases hj3 with ⟨hu, hv'⟩ | ⟨hu, hv'⟩ <;> rcases hf3_inc with h | h <;>
            [exact (h.symm.trans hu) ▸ List.get_mem _ _; exact (h.symm.trans hv') ▸ List.get_mem _ _;
             exact (h.symm.trans hu) ▸ List.get_mem _ _; exact (h.symm.trans hv') ▸ List.get_mem _ _]
        exact Finset.disjoint_left.mp (hF_disj f3 hf3_nt e_star he_star hne_f3)
          (List.mem_toFinset.mpr hv_in3) (List.mem_toFinset.mpr hvK)
      let c := if G.u f3 = v then G.v f3 else G.u f3
      have hjo_vc : G.joins f3 v c := by
        rcases hf3_inc with h | h
        · simp only [c, h, ↓reduceIte]; exact Or.inl ⟨h, rfl⟩
        · have hne : G.u f3 ≠ v := fun hu => G.loopless f3 (hu.trans h.symm)
          simp only [c, hne, ↓reduceIte]; exact Or.inr ⟨rfl, h⟩
      have ⟨_, hcU, hpc, hpe_c, hdc⟩ :
          c ≠ v_root ∧ c ∈ U ∧ T.parentV c = v ∧ T.parentE c = some f3 ∧ T.dist c = T.dist v + 1 := by
        rcases bfsTree_edge_parent_dichotomy T hf3_T hjo_vc with ⟨_, _, _, hpe3, _⟩ | hgood
        · have hsame := Option.some.inj (hpe_v.symm.trans hpe3)
          exact absurd (hsame ▸ hfp_K) hf3_nK
        · exact hgood
      have hDc_no_cyc : ∀ (d : ℕ) (w : Fin n), w ∈ subTree c → T.dist w = T.dist c + d →
          ∀ (f : Fin m) (hf : f ∈ nonTree), w ∉ vsF f hf := by
        intro d
        induction d with
        | zero =>
            intro w hw hdw f hf hwF
            have hwc : w = c := by
              by_contra hne
              have hp_in := hsub_parent c hcU w hw hne
              have hd_ge := hsub_dist c hcU (T.parentV w) hp_in
              have hwx : w ≠ v_root := fun h => by rw [h, T.hdist_x] at hdw; omega
              have hdp := (T.hparent w (Finset.mem_filter.mp hw).1 hwx).choose_spec.2.2.2.1; omega
            subst hwc
            have hmax_f := hmax_lca ⟨f, hf⟩ (Finset.mem_attach _ _)
            dsimp only at hmax_f
            have hc_ne_lca : c ≠ lca f hf := fun heq => by rw [← heq] at hmax_f; omega
            obtain ⟨_, _, hpc_in, fp_c, hpec', hfpc_in⟩ := (hF_spec f hf).2.2.2.2.2.2.2 c hwF hc_ne_lca
            rw [hpc] at hpc_in
            have hfp_eq : fp_c = f3 := Option.some.inj (hpec'.symm.trans hpe_c)
            by_cases hfe : f = e_star
            · subst hfe; exact hf3_nK (hfp_eq ▸ hfpc_in)
            · exact Finset.disjoint_left.mp (hF_disj f hf e_star he_star hfe)
                (List.mem_toFinset.mpr hpc_in) (List.mem_toFinset.mpr hvK)
        | succ d ih =>
            intro w hw hdw f hf hwF
            have hne_c : w ≠ c := fun h => by rw [h] at hdw; omega
            have hmax_f := hmax_lca ⟨f, hf⟩ (Finset.mem_attach _ _)
            dsimp only at hmax_f
            have hw_ne_lca : w ≠ lca f hf := fun heq => by rw [← heq] at hmax_f; omega
            obtain ⟨_, hwx, hpw_in, _⟩ := (hF_spec f hf).2.2.2.2.2.2.2 w hwF hw_ne_lca
            have hpw_sub := hsub_parent c hcU w hw hne_c
            have hdp := (T.hparent w (Finset.mem_filter.mp hw).1 hwx).choose_spec.2.2.2.1
            exact ih (T.parentV w) hpw_sub (by omega) f hf hpw_in
      have hc_nK : c ∉ vsK := hDc_no_cyc 0 c (hsub_self c hcU) (by omega) e_star he_star
      have hDc_in_T : ∀ w ∈ subTree c, ∀ g ∈ G.internalEdges U, G.incVertex g w → g ∈ T.edges := by
        intro w hw g hgU hginc
        by_contra hgT
        have hg_nt : g ∈ nonTree := Finset.mem_sdiff.mpr ⟨hgU, hgT⟩
        obtain ⟨hcycg, _, _, _, hg_mem, _, _, _⟩ := hF_spec g hg_nt
        obtain ⟨idxg, hidxg⟩ := List.mem_iff_get.mp hg_mem
        have hjg := hcycg.2.2.2.2 idxg.val (by have := hcycg.2.1; have := idxg.isLt; omega) idxg.isLt
        rw [hidxg] at hjg
        have hw_in : w ∈ vsF g hg_nt := by
          rcases hjg with ⟨hu, hv'⟩ | ⟨hu, hv'⟩ <;> rcases hginc with h | h <;>
            [exact (h.symm.trans hu) ▸ List.get_mem _ _; exact (h.symm.trans hv') ▸ List.get_mem _ _;
             exact (h.symm.trans hu) ▸ List.get_mem _ _; exact (h.symm.trans hv') ▸ List.get_mem _ _]
        have hdge := hsub_dist c hcU w hw
        exact hDc_no_cyc (T.dist w - T.dist c) w hw (by omega) g hg_nt hw_in
      have hatt_c2 : att c = 2 :=
        hanging_subtree_singleton_att2 T att extV hdeg_part hext_other hatt_le2 hatt_uniq hno_adj
          hcU hpc hpe_c hdc hjo_vc hf3_U (subTree c) (fun _ hw => (Finset.mem_filter.mp hw).1)
          (hsub_dist c hcU) (hsub_self c hcU) (hsub_parent c hcU) (hsub_child c hcU) hDc_in_T
      exact ⟨c, hcU, hc_nK, ⟨f3, hjo_vc⟩, hatt_c2⟩
  -- Finally, extract 3 consecutive vertices `u₀ — u₁ — u₂` of `vsK \ {aK}` along the cycle `K_{e*}` (`LK ≥ 5`)!
  obtain ⟨idx0, hidx0⟩ := List.mem_iff_get.mp haK_mem
  let LK := esK.length
  have hvlK : vsK.length = LK := hK_cyc.2.1.symm
  have hvlK' : (vsF e_star he_star).length = LK := hvlK
  have hLK5 : 5 ≤ LK := hK_ge5
  let uK (k : ℕ) : Fin n := vsK.get ⟨(idx0.val + 1 + k) % LK, by have := Nat.mod_lt (idx0.val + 1 + k) (by omega : 0 < LK); omega⟩
  let eK (k : ℕ) : Fin m := esK.get ⟨(idx0.val + 1 + k) % LK, Nat.mod_lt _ (by omega)⟩
  have huK_mem : ∀ k, uK k ∈ vsK := fun k => List.get_mem _ _
  have huK_U : ∀ k, uK k ∈ U := fun k => hK_inU _ (huK_mem k)
  have huK_ne_a : ∀ k, k < 4 → uK k ≠ aK := fun k hk heq => by
    dsimp only [uK, aK] at heq
    rw [← hidx0] at heq
    have h1 := congrArg Fin.val (List.nodup_iff_injective_get.mp hK_cyc.2.2.1 heq)
    dsimp only at h1
    have hi0 : idx0.val < LK := by have := idx0.isLt; omega
    have h2 := mod_add_eq_ite hi0 (by omega : 1 + k < LK)
    rw [add_assoc] at h1; rw [h2] at h1; split_ifs at h1 <;> omega
  have huK_inj : ∀ a b, a < 4 → b < 4 → uK a = uK b → a = b := fun a b ha hb heq => by
    have h1 := congrArg Fin.val (List.nodup_iff_injective_get.mp hK_cyc.2.2.1 heq)
    dsimp only at h1
    have hi0 : idx0.val < LK := by have := idx0.isLt; omega
    rw [add_assoc, mod_add_eq_ite hi0 (by omega : 1 + a < LK),
        add_assoc, mod_add_eq_ite hi0 (by omega : 1 + b < LK)] at h1
    split_ifs at h1 <;> omega
  have heK_inj : ∀ a b, a < 3 → b < 3 → eK a = eK b → a = b := fun a b ha hb heq => by
    have h1 := congrArg Fin.val (List.nodup_iff_injective_get.mp hK_cyc.2.2.2.1 heq)
    dsimp only at h1
    have hi0 : idx0.val < LK := by have := idx0.isLt; omega
    rw [add_assoc, mod_add_eq_ite hi0 (by omega : 1 + a < LK),
        add_assoc, mod_add_eq_ite hi0 (by omega : 1 + b < LK)] at h1
    split_ifs at h1 <;> omega
  have heK_jo : ∀ k, G.joins (eK k) (uK k) (uK (k + 1)) := fun k => by
    have hlt1 : (idx0.val + 1 + k) % LK < vsK.length := by have := Nat.mod_lt (idx0.val + 1 + k) (by omega : 0 < LK); omega
    have hlt2 : (idx0.val + 1 + (k + 1)) % LK < vsK.length := by have := Nat.mod_lt (idx0.val + 1 + (k + 1)) (by omega : 0 < LK); omega
    have hj := hK_cyc.2.2.2.2 ((idx0.val + 1 + k) % LK) hlt1 (Nat.mod_lt _ (by omega))
    have hnext : (⟨((idx0.val + 1 + k) % LK + 1) % vsK.length, Nat.mod_lt _ (by omega)⟩ : Fin vsK.length) =
        ⟨(idx0.val + 1 + (k + 1)) % LK, hlt2⟩ := by
      apply Fin.ext; dsimp only
      rw [show ((idx0.val + 1 + k) % LK + 1) % vsK.length = ((idx0.val + 1 + k) % LK + 1) % LK from congrArg (_ % ·) hvlK,
          ← add_assoc (idx0.val + 1) k 1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hnext] at hj; exact hj
  have hno_two_hang : ∀ (i j : ℕ), i < 4 → j < 4 → i ≠ j →
      ∀ c₁ ∈ U, ∀ c₂ ∈ U, (∃ f₁, G.joins f₁ (uK i) c₁) → (∃ f₂, G.joins f₂ (uK j) c₂) →
      att c₁ = 2 → att c₂ = 2 → False := by
    intro i j hi hj hij c₁ hc1 c₂ hc2 ⟨f₁, hj1⟩ ⟨f₂, hj2⟩ ha1 ha2
    have hc12 : c₁ = c₂ := hatt_uniq c₁ hc1 c₂ hc2 ha1 ha2
    subst hc12
    have hne_f : f₁ ≠ f₂ := fun heq => by
      subst heq
      have hu_eq : uK i = uK j := ((joins_iff_inc_other.mp (joins_symm.mp hj1)).2.symm).trans
        (joins_iff_inc_other.mp (joins_symm.mp hj2)).2
      exact hij (huK_inj i j hi hj hu_eq)
    have hf1_in : f₁ ∈ G.incEdges c₁ ∩ G.internalEdges U :=
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (joins_iff_inc_other.mp (joins_symm.mp hj1)).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rcases hj1 with ⟨a, b⟩ | ⟨a, b⟩
          · exact ⟨a ▸ huK_U i, b ▸ hc1⟩
          · exact ⟨a ▸ hc1, b ▸ huK_U i⟩⟩⟩
    have hf2_in : f₂ ∈ G.incEdges c₁ ∩ G.internalEdges U :=
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (joins_iff_inc_other.mp (joins_symm.mp hj2)).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rcases hj2 with ⟨a, b⟩ | ⟨a, b⟩
          · exact ⟨a ▸ huK_U j, b ▸ hc1⟩
          · exact ⟨a ▸ hc1, b ▸ huK_U j⟩⟩⟩
    have hdeg_ge2 : 2 ≤ (G.incEdges c₁ ∩ G.internalEdges U).card := by
      have hsub : ({f₁, f₂} : Finset (Fin m)) ⊆ G.incEdges c₁ ∩ G.internalEdges U :=
        Finset.insert_subset_iff.mpr ⟨hf1_in, Finset.singleton_subset_iff.mpr hf2_in⟩
      have := Finset.card_le_card hsub; rwa [Finset.card_pair hne_f] at this
    have := hdeg_part c₁ hc1; omega
  have hhang_kill : ∀ (i j : ℕ), i < 4 → j < 4 → i ≠ j →
      ∀ f_ij, G.joins f_ij (uK i) (uK j) →
      ∀ c ∈ U, c ∉ vsK → ∀ f_c, G.joins f_c (uK i) c → att c = 2 → False := by
    intro i j hi hj hij f_ij hjo_ij c hcU hc_nK f_c hjo_c hac2
    have haj : att (uK j) = 1 := by
      rcases hv_dichotomy (uK j) (huK_mem j) (huK_ne_a j hj) with h | ⟨c2, hc2U, _, hf2, ha2⟩
      · exact h
      · exact absurd (hno_two_hang i j hi hj hij c hcU c2 hc2U ⟨f_c, hjo_c⟩ hf2 hac2 ha2) id
    have hcu_i : c ≠ uK i := fun h => hc_nK (h ▸ huK_mem i)
    have hcu_j : c ≠ uK j := fun h => hc_nK (h ▸ huK_mem j)
    have hu_ij : uK i ≠ uK j := fun h => hij (huK_inj i j hi hj h)
    have hf_ne : f_c ≠ f_ij := fun heq => by
      subst heq
      exact hcu_j (((joins_iff_inc_other.mp hjo_c).2.symm).trans (joins_iff_inc_other.mp hjo_ij).2)
    exact hno_path2 c hcU (uK i) (huK_U i) (uK j) (huK_U j) f_c f_ij
      hcu_i hu_ij hcu_j hf_ne (joins_symm.mp hjo_c) hjo_ij (Or.inl ⟨hac2, by change 1 ≤ att (uK j); omega⟩)
  rcases hv_dichotomy (uK 0) (huK_mem 0) (huK_ne_a 0 (by omega)) with ha0 | ⟨c0, hc0U, hc0_nK, ⟨f0, hj0⟩, hac0⟩
  · rcases hv_dichotomy (uK 1) (huK_mem 1) (huK_ne_a 1 (by omega)) with ha1 | ⟨c1, hc1U, hc1_nK, ⟨f1, hj1⟩, hac1⟩
    · rcases hv_dichotomy (uK 2) (huK_mem 2) (huK_ne_a 2 (by omega)) with ha2 | ⟨c2, hc2U, hc2_nK, ⟨f2, hj2⟩, hac2⟩
      · exact hno_path2 (uK 0) (huK_U 0) (uK 1) (huK_U 1) (uK 2) (huK_U 2) (eK 0) (eK 1)
          (fun h => by have := huK_inj 0 1 (by omega) (by omega) h; omega)
          (fun h => by have := huK_inj 1 2 (by omega) (by omega) h; omega)
          (fun h => by have := huK_inj 0 2 (by omega) (by omega) h; omega)
          (fun h => by have := heK_inj 0 1 (by omega) (by omega) h; omega)
          (heK_jo 0) (heK_jo 1) (Or.inr ⟨by change 1 ≤ att (uK 0); omega, by change 1 ≤ att (uK 1); omega, by change 1 ≤ att (uK 2); omega⟩)
      · exact hhang_kill 2 1 (by omega) (by omega) (by omega) (eK 1) (joins_symm.mp (heK_jo 1)) c2 hc2U hc2_nK f2 hj2 hac2
    · exact hhang_kill 1 0 (by omega) (by omega) (by omega) (eK 0) (joins_symm.mp (heK_jo 0)) c1 hc1U hc1_nK f1 hj1 hac1
  · exact hhang_kill 0 1 (by omega) (by omega) (by omega) (eK 0) (heK_jo 0) c0 hc0U hc0_nK f0 hj0 hac0

end LemmaOneExterior

end PetersenNC
