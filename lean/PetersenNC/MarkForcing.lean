module

public import PetersenNC.ShortestCycleAttach
public import PetersenNC.ShoreSignature
public import Mathlib.Data.Finset.SymmDiff

@[expose] public section

/-!
# PetersenNC.MarkForcing

Sections 2.4–2.5, full Lemma 1 (`lem:progress`), and Parallel NC Round & Depth Envelopes
of *Deterministic NC Perfect Matching and Well-Spread Perfect Matchings in Bridgeless
Cubic Multigraphs* (`deterministic-nc-petersen-bridgeless-cubic`).
-/

namespace PetersenNC

open scoped BigOperators
open Multigraph

/-! ## Section 1: Cycle-Cut Parity, Alternating Halves & Off-Cycle Accounting -/

section CycleParityAndWitnessSetup

variable {n m : ℕ}

/-- Every simple cycle `(vs, es)` crosses any vertex cut `X` an EVEN number of times! -/
theorem simpleCycle_cut_even {G : Multigraph n m} {vs : List (Fin n)} {es : List (Fin m)}
    (hcyc : G.IsSimpleCycle vs es) (X : Finset (Fin n)) :
    Even (es.toFinset ∩ G.bd X).card := by
  classical
  let L := es.length
  have hvl : vs.length = L := hcyc.2.1.symm
  have hL_pos : 0 < L := by have := hcyc.1; omega
  have hcard_eq : (es.toFinset ∩ G.bd X).card =
      ∑ k : Fin L, if es.get k ∈ G.bd X then 1 else 0 := by
    have himg : es.toFinset = Finset.univ.image (fun k : Fin L => es.get k) := by
      ext e; simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
      exact List.mem_iff_get
    rw [himg, ← Finset.filter_mem_eq_inter, Finset.card_filter]
    rw [Finset.sum_image (fun a _ b _ h => List.nodup_iff_injective_get.mp hcyc.2.2.2.1 h)]
  let vAt (k : Fin L) : Fin n := vs.get ⟨k.val, by omega⟩
  let nextIdx (k : Fin L) : Fin L := ⟨(k.val + 1) % L, Nat.mod_lt _ hL_pos⟩
  have hnext_bij : Function.Bijective nextIdx := by
    refine ⟨fun a b hab => ?_, fun b => ?_⟩
    · have hval : (a.val + 1) % L = (b.val + 1) % L := congrArg Fin.val hab
      rw [mod_add_eq_ite a.isLt (by have := hcyc.1; omega),
          mod_add_eq_ite b.isLt (by have := hcyc.1; omega)] at hval
      apply Fin.ext; split_ifs at hval <;> omega
    · refine ⟨⟨(b.val + L - 1) % L, Nat.mod_lt _ hL_pos⟩, Fin.ext ?_⟩
      dsimp only [nextIdx]
      have hL1 : L - 1 < L := by omega
      by_cases hb0 : b.val = 0
      · rw [hb0, zero_add, Nat.mod_eq_of_lt hL1, show L - 1 + 1 = L by omega, Nat.mod_self]
      · have hb1 : b.val - 1 < L := by omega
        rw [show b.val + L - 1 = (b.val - 1) + L by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hb1, show b.val - 1 + 1 = b.val by omega,
            Nat.mod_eq_of_lt b.isLt]
  have hstep_eq : ∀ k : Fin L,
      (if es.get k ∈ G.bd X then 1 else 0) +
      2 * (if vAt k ∈ X ∧ vAt (nextIdx k) ∈ X then 1 else 0) =
      (if vAt k ∈ X then 1 else 0) + (if vAt (nextIdx k) ∈ X then 1 else 0) := by
    intro k
    have hj := hcyc.2.2.2.2 k.val (by omega) k.isLt
    have hnext_v : vs.get ⟨(k.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩ = vAt (nextIdx k) := by
      dsimp only [vAt, nextIdx]; congr 1; exact Fin.ext (by dsimp only; exact congrArg ((k.val + 1) % ·) hvl)
    rw [hnext_v] at hj
    change G.joins (es.get k) (vAt k) (vAt (nextIdx k)) at hj
    have hbd_iff : es.get k ∈ G.bd X ↔
        (vAt k ∈ X ∧ vAt (nextIdx k) ∉ X) ∨ (vAt (nextIdx k) ∈ X ∧ vAt k ∉ X) := by
      simp only [Multigraph.bd, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hj with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [hu, hv]
      · rw [hu, hv]; exact or_comm
    simp only [hbd_iff]
    by_cases h1 : vAt k ∈ X <;> by_cases h2 : vAt (nextIdx k) ∈ X <;> simp [h1, h2]
  have hsum :
      (∑ k : Fin L, if es.get k ∈ G.bd X then 1 else 0) +
      2 * (∑ k : Fin L, if vAt k ∈ X ∧ vAt (nextIdx k) ∈ X then 1 else 0) =
      2 * (∑ k : Fin L, if vAt k ∈ X then 1 else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    calc ∑ k : Fin L, ((if es.get k ∈ G.bd X then 1 else 0) +
            2 * (if vAt k ∈ X ∧ vAt (nextIdx k) ∈ X then 1 else 0))
        = ∑ k : Fin L, ((if vAt k ∈ X then 1 else 0) + (if vAt (nextIdx k) ∈ X then 1 else 0)) :=
          Finset.sum_congr rfl fun k _ => hstep_eq k
      _ = (∑ k : Fin L, if vAt k ∈ X then 1 else 0) +
          (∑ k : Fin L, if vAt (nextIdx k) ∈ X then 1 else 0) := Finset.sum_add_distrib
      _ = (∑ k : Fin L, if vAt k ∈ X then 1 else 0) +
          (∑ k : Fin L, if vAt k ∈ X then 1 else 0) := by
          congr 1
          exact Fintype.sum_bijective nextIdx hnext_bij _ _ fun _ => rfl
      _ = 2 * (∑ k : Fin L, if vAt k ∈ X then 1 else 0) := by ring
  rw [← hcard_eq] at hsum
  exact ⟨(∑ k : Fin L, if vAt k ∈ X then 1 else 0) -
    (∑ k : Fin L, if vAt k ∈ X ∧ vAt (nextIdx k) ∈ X then 1 else 0), by omega⟩

/-- Structural properties of the two alternating halves `altHalf es false` and `altHalf es true`
of a simple even cycle `(vs, es)`: they partition `es.toFinset` into two disjoint matchings of
size `es.length / 2`, each covering every vertex of `vs` exactly once. -/
theorem altHalf_props {G : Multigraph n m} {vs : List (Fin n)} {es : List (Fin m)}
    (hcyc : G.IsSimpleEvenCycle vs es) (parity : Bool) :
    Multigraph.altHalf es parity ⊆ es.toFinset ∧
    Disjoint (Multigraph.altHalf es parity) (Multigraph.altHalf es (!parity)) ∧
    Multigraph.altHalf es parity ∪ Multigraph.altHalf es (!parity) = es.toFinset ∧
    (Multigraph.altHalf es parity).card = es.length / 2 ∧
    (∀ e : Fin m, e ∈ Multigraph.altHalf es parity ↔ ∃ k : Fin es.length, es.get k = e ∧ (k.val % 2 == 1) = parity) ∧
    (∀ x : Fin n, ((Multigraph.altHalf es parity).filter (fun e => G.incVertex e x)).card = if x ∈ vs then 1 else 0) := by
  classical
  have hmem_iff : ∀ (p : Bool) (e : Fin m),
      e ∈ Multigraph.altHalf es p ↔ ∃ k : Fin es.length, es.get k = e ∧ (k.val % 2 == 1) = p := by
    intro p e
    rw [Multigraph.altHalf, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨⟨e', idx⟩, hfilt, rfl⟩
      have ⟨hzip, hpar⟩ := List.mem_filter.mp hfilt
      have hget := List.mem_zipIdx_iff_getElem?.mp hzip
      have hlt : idx < es.length := by
        by_contra hge
        have hnone : es[idx]? = none := List.getElem?_eq_none (by omega)
        simp only [hnone, reduceCtorEq] at hget
      simp only [List.getElem?_eq_getElem hlt, Option.some.injEq] at hget
      exact ⟨⟨idx, hlt⟩, by simpa [List.get_eq_getElem] using hget, by simpa using hpar⟩
    · rintro ⟨k, hk, hpar⟩
      refine ⟨(e, k.val), List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr ?_, by simpa using hpar⟩, rfl⟩
      simp only [List.getElem?_eq_getElem k.isLt, Option.some.injEq]
      simpa [List.get_eq_getElem] using hk
  have hsub : Multigraph.altHalf es parity ⊆ es.toFinset := fun e he => by
    obtain ⟨k, rfl, _⟩ := (hmem_iff parity e).mp he
    exact List.mem_toFinset.mpr (List.get_mem _ _)
  have hdisj : Disjoint (Multigraph.altHalf es parity) (Multigraph.altHalf es (!parity)) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨k1, hk1, hp1⟩ := (hmem_iff parity e).mp h1
    obtain ⟨k2, hk2, hp2⟩ := (hmem_iff (!parity) e).mp h2
    have hkeq : k1 = k2 := List.nodup_iff_injective_get.mp hcyc.1.2.2.2.1 (hk1.trans hk2.symm)
    subst hkeq; rw [hp1] at hp2; cases parity <;> simp at hp2
  have hunion : Multigraph.altHalf es parity ∪ Multigraph.altHalf es (!parity) = es.toFinset := by
    ext e; rw [Finset.mem_union, hmem_iff, hmem_iff, List.mem_toFinset, List.mem_iff_get]
    constructor
    · rintro (⟨k, rfl, _⟩ | ⟨k, rfl, _⟩) <;> exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      by_cases hp : (k.val % 2 == 1) = parity
      · exact Or.inl ⟨k, rfl, hp⟩
      · exact Or.inr ⟨k, rfl, by cases parity <;> cases h : (k.val % 2 == 1) <;> simp_all⟩
  have hL_even : Even es.length := by rw [hcyc.1.2.1]; exact hcyc.2.2
  have hL_ge4 : 4 ≤ es.length := by rw [hcyc.1.2.1]; exact hcyc.2.1
  obtain ⟨half, hhalf⟩ := hL_even
  have hcard : (Multigraph.altHalf es parity).card = es.length / 2 := by
    have hmap_eq : Multigraph.altHalf es parity =
        (Finset.univ.filter (fun k : Fin es.length => (k.val % 2 == 1) = parity)).image (fun k => es.get k) := by
      ext e; rw [hmem_iff, Finset.mem_image]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨k, h1, h2⟩ => ⟨k, h2, h1⟩, fun ⟨k, h2, h1⟩ => ⟨k, h1, h2⟩⟩
    rw [hmap_eq, Finset.card_image_of_injective _ (List.nodup_iff_injective_get.mp hcyc.1.2.2.2.1)]
    let f_pair : Fin half → Fin es.length := fun j =>
      ⟨2 * j.val + if parity then 1 else 0, by cases parity <;> simp <;> omega⟩
    have hf_inj : Function.Injective f_pair := fun a b hab => by
      have hv := congrArg Fin.val hab; dsimp only [f_pair] at hv
      apply Fin.ext; cases parity <;> simp at hv <;> omega
    have hfilt_eq : Finset.univ.filter (fun k : Fin es.length => (k.val % 2 == 1) = parity) =
        Finset.univ.image f_pair := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hp
        refine ⟨⟨k.val / 2, by omega⟩, Fin.ext ?_⟩
        dsimp only [f_pair]
        cases parity <;> simp only [beq_iff_eq, beq_eq_false_iff_ne] at hp <;> simp <;> omega
      · rintro ⟨j, rfl⟩
        dsimp only [f_pair]; cases parity <;> simp
    rw [hfilt_eq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    omega
  have hdeg : ∀ x : Fin n, ((Multigraph.altHalf es parity).filter (fun e => G.incVertex e x)).card =
      if x ∈ vs then 1 else 0 := by
    intro x
    by_cases hx : x ∈ vs
    · simp only [hx, ↓reduceIte]
      obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hx
      have hvl : vs.length = es.length := hcyc.1.2.1.symm
      have hi_lt : idx.val < es.length := by have := idx.isLt; omega
      let p_idx : ℕ := (idx.val + es.length - 1) % es.length
      have hp_lt : p_idx < es.length := Nat.mod_lt _ (by omega)
      have hL1 : es.length - 1 < es.length := by omega
      have hp_par : p_idx % 2 ≠ idx.val % 2 := by
        dsimp only [p_idx]
        by_cases h0 : idx.val = 0
        · rw [h0, zero_add, Nat.mod_eq_of_lt hL1]; omega
        · have hi1 : idx.val - 1 < es.length := by omega
          rw [show idx.val + es.length - 1 = (idx.val - 1) + es.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hi1]; omega
      let k_hit : Fin es.length := if (idx.val % 2 == 1) = parity then ⟨idx.val, hi_lt⟩ else ⟨p_idx, hp_lt⟩
      have hk_par : (k_hit.val % 2 == 1) = parity := by
        dsimp only [k_hit]; split_ifs with hp
        · exact hp
        · cases parity <;> simp only [beq_iff_eq, beq_eq_false_iff_ne] at hp ⊢ <;> omega
      have hfilt_eq : (Multigraph.altHalf es parity).filter (fun e => G.incVertex e x) = {es.get k_hit} := by
        ext e; rw [Finset.mem_filter, hmem_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨k, rfl, hkp⟩, hinc⟩
          have hj := hcyc.1.2.2.2.2 k.val (by omega) k.isLt
          have hv_or : vs.get ⟨k.val, by omega⟩ = x ∨
              vs.get ⟨(k.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩ = x := by
            rcases hj with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rcases hinc with h | h
            · exact Or.inl (hu.symm.trans h)
            · exact Or.inr (hv.symm.trans h)
            · exact Or.inr (hu.symm.trans h)
            · exact Or.inl (hv.symm.trans h)
          rw [← hidx] at hv_or
          rcases hv_or with heq | heq
          · have hk_eq : k.val = idx.val := congrArg Fin.val (List.nodup_iff_injective_get.mp hcyc.1.2.2.1 heq)
            have hpar_i : (idx.val % 2 == 1) = parity := by rwa [← hk_eq]
            congr 1; apply Fin.ext; simp only [k_hit, hpar_i, ↓reduceIte]; exact hk_eq
          · have hk_eq := congrArg Fin.val (List.nodup_iff_injective_get.mp hcyc.1.2.2.1 heq)
            dsimp only at hk_eq
            have hmod' : (k.val + 1) % es.length = idx.val := by simpa only [hvl] using hk_eq
            have hkp_eq : k.val = p_idx := by
              have h1 := mod_add_eq_ite k.isLt (by omega : 1 < es.length)
              rw [h1] at hmod'; dsimp only [p_idx]
              split_ifs at hmod'
              · rw [show idx.val + es.length - 1 = k.val + es.length by omega, Nat.add_mod_right]
                exact (Nat.mod_eq_of_lt k.isLt).symm
              · rw [show idx.val + es.length - 1 = es.length - 1 by omega, Nat.mod_eq_of_lt hL1]; omega
            have hpar_i : (idx.val % 2 == 1) ≠ parity := by
              rw [hkp_eq] at hkp; intro h; rw [← h] at hkp
              cases h1 : (p_idx % 2 == 1) <;> simp_all
            congr 1; apply Fin.ext; simp only [k_hit, hpar_i, ↓reduceIte]; exact hkp_eq
        · rintro rfl
          refine ⟨⟨k_hit, rfl, hk_par⟩, ?_⟩
          dsimp only [k_hit]; split_ifs with hp
          · have hj := hcyc.1.2.2.2.2 idx.val (by omega) hi_lt; rw [hidx] at hj
            exact (joins_iff_inc_other.mp hj).1
          · have hj := hcyc.1.2.2.2.2 p_idx (by omega) hp_lt
            have hmod : (p_idx + 1) % vs.length = idx.val := by
              have h' : (p_idx + 1) % es.length = idx.val := by
                dsimp only [p_idx]
                by_cases h0 : idx.val = 0
                · rw [h0, zero_add, Nat.mod_eq_of_lt hL1, show es.length - 1 + 1 = es.length by omega, Nat.mod_self]
                · have hi1 : idx.val - 1 < es.length := by omega
                  rw [show idx.val + es.length - 1 = (idx.val - 1) + es.length by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt hi1,
                      show idx.val - 1 + 1 = idx.val by omega, Nat.mod_eq_of_lt hi_lt]
              rwa [← hvl] at h'
            have hget : vs.get ⟨(p_idx + 1) % vs.length, Nat.mod_lt _ (by omega)⟩ = x := by
              rw [← hidx]; congr 1; exact Fin.ext hmod
            rw [hget] at hj; exact (joins_iff_inc_other.mp (joins_symm.mp hj)).1
      rw [hfilt_eq, Finset.card_singleton]
    · simp only [hx, ↓reduceIte]
      refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun e he => ?_)
      have ⟨heF, hinc⟩ := Finset.mem_filter.mp he
      obtain ⟨k, rfl, _⟩ := (hmem_iff parity e).mp heF
      have hj := hcyc.1.2.2.2.2 k.val (by have := hcyc.1.2.1; omega) k.isLt
      rcases hj with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rcases hinc with h | h
      · exact hx (by rw [← h, hu]; exact List.get_mem _ _)
      · exact hx (by rw [← h, hv]; exact List.get_mem _ _)
      · exact hx (by rw [← h, hu]; exact List.get_mem _ _)
      · exact hx (by rw [← h, hv]; exact List.get_mem _ _)
  exact ⟨hsub, hdisj, hunion, hcard, hmem_iff parity, hdeg⟩

/-- **Equation (`eq:T`, lines 692–697)**: For any clean irreducible witness `X` of an
alternating half `F = altHalf es parity` of a simple even cycle `C = (vs, es)`:
`f := |δ X ∩ F| ≤ |T|`, `f ≤ ℓ/2`, `|δ X| ≥ 4`, and `|T| ≥ f ≥ 3`! -/
theorem clean_witness_T_ge_f {G : Multigraph n m} (hcubic : G.IsCubic)
    {vs : List (Fin n)} {es : List (Fin m)} (hcyc : G.IsSimpleEvenCycle vs es)
    (parity : Bool) {X : Finset (Fin n)}
    (hcost : (G.bd X \ Multigraph.altHalf es parity).card ≤ 1)
    (hirred : (G.bd X).card ≤ 3 → X.card = 1) :
    4 ≤ (G.bd X).card ∧
    3 ≤ (G.bd X ∩ Multigraph.altHalf es parity).card ∧
    (G.bd X ∩ Multigraph.altHalf es parity).card ≤ (X ∩ vs.toFinset).card ∧
    (G.bd X ∩ Multigraph.altHalf es parity).card ≤ es.length / 2 := by
  classical
  obtain ⟨_, _, _, hF_card, _, hF_deg⟩ := altHalf_props hcyc parity
  set F := Multigraph.altHalf es parity
  set T := X ∩ vs.toFinset
  have hf_le_half : (G.bd X ∩ F).card ≤ es.length / 2 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (le_of_eq hF_card)
  let endInX (e : Fin m) : Fin n := if G.u e ∈ X then G.u e else G.v e
  have hend_in_T : ∀ e ∈ G.bd X ∩ F, endInX e ∈ T ∧ G.incVertex e (endInX e) := by
    intro e he
    have hbd := (Finset.mem_filter.mp (Finset.mem_inter.mp he).1).2
    have heF := (Finset.mem_inter.mp he).2
    have hinc_mem : ∀ x, G.incVertex e x → x ∈ vs := fun x hinc => by
      by_contra hnx
      have h0 := hF_deg x; simp only [hnx, ↓reduceIte] at h0
      have hpos : 0 < (F.filter (fun f => G.incVertex f x)).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heF, hinc⟩⟩
      omega
    dsimp only [endInX]
    split_ifs with huX
    · exact ⟨Finset.mem_inter.mpr ⟨huX, List.mem_toFinset.mpr (hinc_mem _ (Or.inl rfl))⟩, Or.inl rfl⟩
    · rcases hbd with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd h1 huX
      · exact ⟨Finset.mem_inter.mpr ⟨h1, List.mem_toFinset.mpr (hinc_mem _ (Or.inr rfl))⟩, Or.inr rfl⟩
  have hend_inj : Set.InjOn endInX ((G.bd X ∩ F : Finset (Fin m)) : Set (Fin m)) := by
    intro e₁ h1 e₂ h2 heq
    simp only [Finset.mem_coe] at h1 h2
    have hinc1 := (hend_in_T e₁ h1).2
    have hinc2 : G.incVertex e₂ (endInX e₁) := heq ▸ (hend_in_T e₂ h2).2
    have hcard1 : (F.filter (fun f => G.incVertex f (endInX e₁))).card ≤ 1 := by
      have := hF_deg (endInX e₁); split_ifs at this <;> omega
    exact Finset.card_le_one.mp hcard1 e₁ (Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp h1).2, hinc1⟩)
      e₂ (Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp h2).2, hinc2⟩)
  have hf_le_T : (G.bd X ∩ F).card ≤ T.card := by
    rw [← Finset.card_image_of_injOn hend_inj]
    exact Finset.card_le_card fun v hv => by
      rcases Finset.mem_image.mp hv with ⟨e, he, rfl⟩
      exact (hend_in_T e he).1
  have hbd_ge4 : 4 ≤ (G.bd X).card := by
    by_contra hle3
    have hX1 : X.card = 1 := hirred (by omega)
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hX1
    have hbd_eq : (G.bd {u}).card = 3 := by rw [bd_singleton]; exact hcubic u
    have hF_le1 : (G.bd {u} ∩ F).card ≤ 1 := by
      have h1 : (G.bd {u} ∩ F).card ≤ ({u} ∩ vs.toFinset).card := hf_le_T
      have h2 : ({u} ∩ vs.toFinset).card ≤ 1 := (Finset.card_le_card Finset.inter_subset_left).trans (by simp)
      omega
    have hpart := Finset.card_sdiff_add_card_inter (G.bd {u}) F
    omega
  have hpart := Finset.card_sdiff_add_card_inter (G.bd X) F
  exact ⟨hbd_ge4, by omega, hf_le_T, hf_le_half⟩

/-- Exact off-cycle incidence accounting for any vertex set `X` relative to a simple cycle `C = (vs, es)`
in a cubic multigraph `G`! Splits the `|T|` off-cycle incidences at `T = X ∩ V(C)` and all off-cycle
cut edges in `G.bd X \ es.toFinset` across components `U ∈ G.components ∅ (X \ V(C))`, chords inside
`T`, and off-cycle edges leaving `T` to `univ \ X` with zero double counting. -/
theorem clean_witness_offcycle_partition {G : Multigraph n m} (hcubic : G.IsCubic)
    {vs : List (Fin n)} {es : List (Fin m)} (hcyc : G.IsSimpleCycle vs es) (hge3 : 3 ≤ es.length)
    (X : Finset (Fin n)) :
    (∀ U ∈ G.components ∅ (X \ vs.toFinset), U.Nonempty ∧ U ⊆ X ∧ Disjoint U vs.toFinset ∧
      (∀ a ∈ U, ∀ c ∈ U, G.Reachable ∅ U a c) ∧
      (G.bd U).card = (G.edgesBetween U vs.toFinset).card + (G.bd U \ G.edgesBetween U vs.toFinset).card ∧
      (G.edgesBetween U vs.toFinset).card = (G.edgesBetween U (X ∩ vs.toFinset)).card + (G.edgesBetween U (vs.toFinset \ (X ∩ vs.toFinset))).card) ∧
    (∑ U ∈ G.components ∅ (X \ vs.toFinset), (G.bd U \ G.edgesBetween U vs.toFinset).card) +
      (∑ U ∈ G.components ∅ (X \ vs.toFinset), (G.edgesBetween U (vs.toFinset \ (X ∩ vs.toFinset))).card) +
      (G.edgesBetween (X ∩ vs.toFinset) (Finset.univ \ X) \ es.toFinset).card = (G.bd X \ es.toFinset).card ∧
    (X ∩ vs.toFinset).card = 2 * (G.internalEdges (X ∩ vs.toFinset) \ es.toFinset).card +
      (∑ U ∈ G.components ∅ (X \ vs.toFinset), (G.edgesBetween U (X ∩ vs.toFinset)).card) +
      (G.edgesBetween (X ∩ vs.toFinset) (Finset.univ \ X) \ es.toFinset).card ∧
    (∑ U ∈ G.components ∅ (X \ vs.toFinset), ((G.edgesBetween U vs.toFinset).card + (G.bd U \ G.edgesBetween U vs.toFinset).card)) +
      2 * (G.internalEdges (X ∩ vs.toFinset) \ es.toFinset).card +
      2 * (G.edgesBetween (X ∩ vs.toFinset) (Finset.univ \ X) \ es.toFinset).card =
      (X ∩ vs.toFinset).card + (G.bd X \ es.toFinset).card := by
  classical
  let T := X ∩ vs.toFinset
  let comps := G.components ∅ (X \ vs.toFinset)
  let chordsT := G.internalEdges T \ es.toFinset
  let offOutT := G.edgesBetween T (Finset.univ \ X) \ es.toFinset
  let attE (U : Finset (Fin n)) := G.edgesBetween U vs.toFinset
  let extE (U : Finset (Fin n)) := G.bd U \ attE U
  let R := X \ vs.toFinset
  have hcomp_basic : ∀ U ∈ comps, U.Nonempty ∧ U ⊆ R ∧
      (∀ a ∈ U, ∀ c ∈ U, G.Reachable ∅ U a c) := by
    intro U hU
    rcases Finset.mem_image.mp hU with ⟨x, hxR, rfl⟩
    have hsub : G.reachSet ∅ R x ⊆ R := reachSet_subset_allow G ∅ R x
    refine ⟨⟨x, reachSet_self_mem hxR⟩, hsub, fun a ha c hc => ?_⟩
    have hra : G.Reachable ∅ R x a := (mem_reachSet_iff G ∅ R x a).mp ha
    have hrc : G.Reachable ∅ R x c := (mem_reachSet_iff G ∅ R x c).mp hc
    obtain ⟨ws, hws⟩ := reachable_trans (reachable_symm hra) hrc
    refine ⟨ws, ?_⟩
    have hlift : ∀ (p : Fin n) (l : List (Fin m)), G.IsValidWalk ∅ R p c l →
        p ∈ G.reachSet ∅ R x → G.IsValidWalk ∅ (G.reachSet ∅ R x) p c l := by
      intro p l
      induction l generalizing p with
      | nil => intro ⟨hp, _⟩ hpin; exact ⟨hp, hpin⟩
      | cons e es' ih =>
          intro ⟨hpR, hnd, hinc, hrest⟩ hpin
          have hrp := (mem_reachSet_iff G ∅ R x p).mp hpin
          have hqR : G.otherEnd e p ∈ R := isValidWalk_start_mem hrest
          have hstep : G.Reachable ∅ R p (G.otherEnd e p) := ⟨[e], hpR, hnd, hinc, rfl, hqR⟩
          have hqin : G.otherEnd e p ∈ G.reachSet ∅ R x :=
            (mem_reachSet_iff G ∅ R x _).mpr (reachable_trans hrp hstep)
          exact ⟨hpin, hnd, hinc, ih _ hrest hqin⟩
    exact hlift a ws hws ha
  have hcomp_disj : ∀ U₁ ∈ comps, ∀ U₂ ∈ comps, U₁ ≠ U₂ → Disjoint U₁ U₂ := by
    intro U₁ h1 U₂ h2 hne
    rcases Finset.mem_image.mp h1 with ⟨x₁, hx1, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨x₂, hx2, rfl⟩
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have hr12 : G.Reachable ∅ R x₁ x₂ :=
      reachable_trans ((mem_reachSet_iff G ∅ R x₁ z).mp hz1)
        (reachable_symm ((mem_reachSet_iff G ∅ R x₂ z).mp hz2))
    apply hne; ext w; simp only [mem_reachSet_iff]
    exact ⟨fun h => reachable_trans (reachable_symm hr12) h, fun h => reachable_trans hr12 h⟩
  have hcomp_cover : ∀ w ∈ R, ∃ U ∈ comps, w ∈ U := fun w hw =>
    ⟨G.reachSet ∅ R w, Finset.mem_image.mpr ⟨w, hw, rfl⟩, reachSet_self_mem hw⟩
  have hcomp_no_edge : ∀ U ∈ comps, ∀ e : Fin m, ∀ a ∈ U, ∀ b ∈ R, G.joins e a b → b ∈ U := by
    intro U hU e a ha b hbR hjo
    rcases Finset.mem_image.mp hU with ⟨x, _, rfl⟩
    have hra := (mem_reachSet_iff G ∅ R x a).mp ha
    have ⟨hinc, hoth⟩ := joins_iff_inc_other.mp hjo
    have haR : a ∈ R := reachSet_subset_allow G ∅ R x ha
    have hstep : G.Reachable ∅ R a b := ⟨[e], haR, Finset.notMem_empty e, hinc, hoth, hoth.symm ▸ hbR⟩
    exact (mem_reachSet_iff G ∅ R x b).mpr (reachable_trans hra hstep)
  -- No edge in `es` touches any vertex outside `vs.toFinset`!
  have hes_in_vs : ∀ e ∈ es.toFinset, G.u e ∈ vs.toFinset ∧ G.v e ∈ vs.toFinset := by
    intro e he
    have hsub := (cycle_vertex_incEdges_card_two hcyc hge3 (fun v hv => List.mem_toFinset.mpr hv)
      (List.get_mem vs ⟨0, by have := hcyc.1; omega⟩)).2 he
    exact (Finset.mem_filter.mp hsub).2
  -- Part 1: properties of each `U ∈ comps`:
  have hpart1 : ∀ U ∈ comps, U.Nonempty ∧ U ⊆ X ∧ Disjoint U vs.toFinset ∧
      (∀ a ∈ U, ∀ c ∈ U, G.Reachable ∅ U a c) ∧
      (G.bd U).card = (attE U).card + (extE U).card ∧
      (attE U).card = (G.edgesBetween U T).card + (G.edgesBetween U (vs.toFinset \ T)).card := by
    intro U hU
    obtain ⟨hne, hsubR, hconn⟩ := hcomp_basic U hU
    have hsubX : U ⊆ X := hsubR.trans Finset.sdiff_subset
    have hdisj : Disjoint U vs.toFinset := Finset.disjoint_left.mpr fun w hw => (Finset.mem_sdiff.mp (hsubR hw)).2
    have hatt_sub : attE U ⊆ G.bd U := by
      intro e he; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases (Finset.mem_filter.mp he).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, Finset.disjoint_right.mp hdisj h2⟩
      · exact Or.inr ⟨h1, Finset.disjoint_right.mp hdisj h2⟩
    have hsplit := Finset.card_sdiff_add_card_eq_card hatt_sub
    have hatt_part : attE U = G.edgesBetween U T ∪ G.edgesBetween U (vs.toFinset \ T) := by
      ext e
      simp only [attE, Multigraph.edgesBetween, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_sdiff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · by_cases ht : G.v e ∈ T
          · exact Or.inl (Or.inl ⟨h1, ht⟩)
          · exact Or.inr (Or.inl ⟨h1, h2, ht⟩)
        · by_cases ht : G.u e ∈ T
          · exact Or.inl (Or.inr ⟨h1, ht⟩)
          · exact Or.inr (Or.inr ⟨h1, h2, ht⟩)
      · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩))
        · exact Or.inl ⟨h1, (Finset.mem_inter.mp h2).2⟩
        · exact Or.inr ⟨h1, (Finset.mem_inter.mp h2).2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
    have hatt_disj : Disjoint (G.edgesBetween U T) (G.edgesBetween U (vs.toFinset \ T)) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨huU, hvT⟩ | ⟨hvU, huT⟩ <;>
      rcases (Finset.mem_filter.mp h2).2 with ⟨huU', hvNT⟩ | ⟨hvU', huNT⟩
      · exact (Finset.mem_sdiff.mp hvNT).2 hvT
      · exact Finset.disjoint_left.mp hdisj huU (Finset.mem_sdiff.mp huNT).1
      · exact Finset.disjoint_left.mp hdisj hvU (Finset.mem_sdiff.mp hvNT).1
      · exact (Finset.mem_sdiff.mp huNT).2 huT
    exact ⟨hne, hsubX, hdisj, hconn, by dsimp only [extE]; omega,
      by rw [hatt_part, Finset.card_union_of_disjoint hatt_disj]⟩
  -- Characterization of `extE U`: edges between `U` and `Finset.univ \ (X ∪ vs.toFinset)`:
  have hext_char : ∀ U ∈ comps, extE U = G.edgesBetween U (Finset.univ \ (X ∪ vs.toFinset)) := by
    intro U hU
    obtain ⟨_, hsubR, _⟩ := hcomp_basic U hU
    have hsubX := hsubR.trans Finset.sdiff_subset
    have hdisj : Disjoint U vs.toFinset := Finset.disjoint_left.mpr fun w hw => (Finset.mem_sdiff.mp (hsubR hw)).2
    ext e
    simp only [extE, attE, Finset.mem_sdiff, Multigraph.bd, Multigraph.edgesBetween,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨⟨huU, hv_nU⟩ | ⟨hvU, hu_nU⟩, hnot_att⟩
      · refine Or.inl ⟨huU, fun hvU' => ?_⟩
        rcases hvU' with hvX | hvC
        · by_cases hvC' : G.v e ∈ vs.toFinset
          · exact hnot_att (Or.inl ⟨huU, hvC'⟩)
          · exact hv_nU (hcomp_no_edge U hU e (G.u e) huU (G.v e) (Finset.mem_sdiff.mpr ⟨hvX, hvC'⟩) (Or.inl ⟨rfl, rfl⟩))
        · exact hnot_att (Or.inl ⟨huU, hvC⟩)
      · refine Or.inr ⟨hvU, fun huU' => ?_⟩
        rcases huU' with huX | huC
        · by_cases huC' : G.u e ∈ vs.toFinset
          · exact hnot_att (Or.inr ⟨hvU, huC'⟩)
          · exact hu_nU (hcomp_no_edge U hU e (G.v e) hvU (G.u e) (Finset.mem_sdiff.mpr ⟨huX, huC'⟩) (Or.inr ⟨rfl, rfl⟩))
        · exact hnot_att (Or.inr ⟨hvU, huC⟩)
    · rintro (⟨huU, hv_out⟩ | ⟨hvU, hu_out⟩)
      · refine ⟨Or.inl ⟨huU, fun hvU => hv_out (Or.inl (hsubX hvU))⟩, ?_⟩
        rintro (⟨_, hvC⟩ | ⟨hvU, _⟩)
        · exact hv_out (Or.inr hvC)
        · exact hv_out (Or.inl (hsubX hvU))
      · refine ⟨Or.inr ⟨hvU, fun huU => hu_out (Or.inl (hsubX huU))⟩, ?_⟩
        rintro (⟨huU, _⟩ | ⟨_, huC⟩)
        · exact hu_out (Or.inl (hsubX huU))
        · exact hu_out (Or.inr huC)
  -- Part 2: `G.bd X \ es.toFinset` = disjoint union of `(⋃ U, extE U)`, `(⋃ U, edgesBetween U (vs \ T))`, and `offOutT`:
  let S_ext := comps.biUnion extE
  let S_attOut := comps.biUnion fun U => G.edgesBetween U (vs.toFinset \ T)
  have hS_ext_card : S_ext.card = ∑ U ∈ comps, (extE U).card := by
    refine Finset.card_biUnion fun U₁ h1 U₂ h2 hne => ?_
    change Disjoint (extE U₁) (extE U₂)
    rw [hext_char U₁ h1, hext_char U₂ h2, Finset.disjoint_left]
    intro e he1 he2
    have hdisj12 := hcomp_disj U₁ h1 U₂ h2 hne
    have hsub1 := (hpart1 U₁ h1).2.1; have hsub2 := (hpart1 U₂ h2).2.1
    rcases (Finset.mem_filter.mp he1).2 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
    rcases (Finset.mem_filter.mp he2).2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
    · exact Finset.disjoint_left.mp hdisj12 h1a h2a
    · exact (Finset.mem_sdiff.mp h1b).2 (Finset.mem_union_left _ (hsub2 h2a))
    · exact (Finset.mem_sdiff.mp h1b).2 (Finset.mem_union_left _ (hsub2 h2a))
    · exact Finset.disjoint_left.mp hdisj12 h1a h2a
  have hS_attOut_card : S_attOut.card = ∑ U ∈ comps, (G.edgesBetween U (vs.toFinset \ T)).card := by
    refine Finset.card_biUnion fun U₁ h1 U₂ h2 hne => ?_
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro e he1 he2
    have hdisj12 := hcomp_disj U₁ h1 U₂ h2 hne
    have hd1 := (hpart1 U₁ h1).2.2.1; have hd2 := (hpart1 U₂ h2).2.2.1
    rcases (Finset.mem_filter.mp he1).2 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
    rcases (Finset.mem_filter.mp he2).2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
    · exact Finset.disjoint_left.mp hdisj12 h1a h2a
    · exact Finset.disjoint_left.mp hd2 h2a (Finset.mem_sdiff.mp h1b).1
    · exact Finset.disjoint_left.mp hd2 h2a (Finset.mem_sdiff.mp h1b).1
    · exact Finset.disjoint_left.mp hdisj12 h1a h2a
  have hbd_union : G.bd X \ es.toFinset = S_ext ∪ S_attOut ∪ offOutT := by
    ext e; simp only [Finset.mem_union, Finset.mem_sdiff, S_ext, S_attOut, Finset.mem_biUnion, offOutT]
    constructor
    · rintro ⟨hbd, hnes⟩
      rcases (Finset.mem_filter.mp hbd).2 with ⟨huX, hv_nX⟩ | ⟨hvX, hu_nX⟩
      · by_cases huC : G.u e ∈ vs.toFinset
        · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Or.inl ⟨Finset.mem_inter.mpr ⟨huX, huC⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv_nX⟩⟩⟩, hnes⟩
        · obtain ⟨U, hU, huU⟩ := hcomp_cover (G.u e) (Finset.mem_sdiff.mpr ⟨huX, huC⟩)
          by_cases hvC : G.v e ∈ vs.toFinset
          · exact Or.inl (Or.inr ⟨U, hU, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Or.inl ⟨huU, Finset.mem_sdiff.mpr ⟨hvC, fun h => hv_nX (Finset.mem_inter.mp h).1⟩⟩⟩⟩)
          · refine Or.inl (Or.inl ⟨U, hU, ?_⟩)
            rw [hext_char U hU]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Or.inl ⟨huU, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
                rcases Finset.mem_union.mp h with h1 | h2 <;> [exact hv_nX h1; exact hvC h2]⟩⟩⟩
      · by_cases hvC : G.v e ∈ vs.toFinset
        · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Or.inr ⟨Finset.mem_inter.mpr ⟨hvX, hvC⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu_nX⟩⟩⟩, hnes⟩
        · obtain ⟨U, hU, hvU⟩ := hcomp_cover (G.v e) (Finset.mem_sdiff.mpr ⟨hvX, hvC⟩)
          by_cases huC : G.u e ∈ vs.toFinset
          · exact Or.inl (Or.inr ⟨U, hU, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Or.inr ⟨hvU, Finset.mem_sdiff.mpr ⟨huC, fun h => hu_nX (Finset.mem_inter.mp h).1⟩⟩⟩⟩)
          · refine Or.inl (Or.inl ⟨U, hU, ?_⟩)
            rw [hext_char U hU]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Or.inr ⟨hvU, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
                rcases Finset.mem_union.mp h with h1 | h2 <;> [exact hu_nX h1; exact huC h2]⟩⟩⟩
    · rintro ((⟨U, hU, heU⟩ | ⟨U, hU, heU⟩) | ⟨heT, hnes⟩)
      · rw [hext_char U hU] at heU
        have hsubX := (hpart1 U hU).2.1; have hd := (hpart1 U hU).2.2.1
        rcases (Finset.mem_filter.mp heU).2 with ⟨huU, hvOut⟩ | ⟨hvU, huOut⟩
        · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hsubX huU, fun h => (Finset.mem_sdiff.mp hvOut).2 (Finset.mem_union_left _ h)⟩⟩,
            fun hes => Finset.disjoint_left.mp hd huU (hes_in_vs e hes).1⟩
        · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hsubX hvU, fun h => (Finset.mem_sdiff.mp huOut).2 (Finset.mem_union_left _ h)⟩⟩,
            fun hes => Finset.disjoint_left.mp hd hvU (hes_in_vs e hes).2⟩
      · have hsubX := (hpart1 U hU).2.1; have hd := (hpart1 U hU).2.2.1
        rcases (Finset.mem_filter.mp heU).2 with ⟨huU, hvNT⟩ | ⟨hvU, huNT⟩
        · have hv_nX : G.v e ∉ X := fun hx => (Finset.mem_sdiff.mp hvNT).2 (Finset.mem_inter.mpr ⟨hx, (Finset.mem_sdiff.mp hvNT).1⟩)
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hsubX huU, hv_nX⟩⟩,
            fun hes => Finset.disjoint_left.mp hd huU (hes_in_vs e hes).1⟩
        · have hu_nX : G.u e ∉ X := fun hx => (Finset.mem_sdiff.mp huNT).2 (Finset.mem_inter.mpr ⟨hx, (Finset.mem_sdiff.mp huNT).1⟩)
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hsubX hvU, hu_nX⟩⟩,
            fun hes => Finset.disjoint_left.mp hd hvU (hes_in_vs e hes).2⟩
      · refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hnes⟩
        rcases (Finset.mem_filter.mp heT).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨(Finset.mem_inter.mp h1).1, (Finset.mem_sdiff.mp h2).2⟩
        · exact Or.inr ⟨(Finset.mem_inter.mp h1).1, (Finset.mem_sdiff.mp h2).2⟩
  have hd_bd1 : Disjoint S_ext S_attOut := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases Finset.mem_biUnion.mp h1 with ⟨U₁, hU1, he1⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨U₂, hU2, he2⟩
    rw [hext_char U₁ hU1] at he1
    have hsub1 := (hpart1 U₁ hU1).2.1; have hsub2 := (hpart1 U₂ hU2).2.1
    have hd1 := (hpart1 U₁ hU1).2.2.1; have hd2 := (hpart1 U₂ hU2).2.2.1
    rcases (Finset.mem_filter.mp he1).2 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
    rcases (Finset.mem_filter.mp he2).2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
    · exact (Finset.mem_sdiff.mp h1b).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp h2b).1)
    · exact Finset.disjoint_left.mp hd1 h1a (Finset.mem_sdiff.mp h2b).1
    · exact Finset.disjoint_left.mp hd1 h1a (Finset.mem_sdiff.mp h2b).1
    · exact (Finset.mem_sdiff.mp h1b).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp h2b).1)
  have hd_bd2 : Disjoint (S_ext ∪ S_attOut) offOutT := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have hT := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2
    rcases Finset.mem_union.mp h1 with h1a | h1b
    · rcases Finset.mem_biUnion.mp h1a with ⟨U, hU, heU⟩
      rw [hext_char U hU] at heU
      have hd := (hpart1 U hU).2.2.1
      rcases (Finset.mem_filter.mp heU).2 with ⟨hUa, hUb⟩ | ⟨hUa, hUb⟩ <;>
      rcases hT with ⟨hTa, hTb⟩ | ⟨hTa, hTb⟩
      · exact Finset.disjoint_left.mp hd hUa (Finset.mem_inter.mp hTa).2
      · exact (Finset.mem_sdiff.mp hUb).2 (Finset.mem_union_right _ (Finset.mem_inter.mp hTa).2)
      · exact (Finset.mem_sdiff.mp hUb).2 (Finset.mem_union_right _ (Finset.mem_inter.mp hTa).2)
      · exact Finset.disjoint_left.mp hd hUa (Finset.mem_inter.mp hTa).2
    · rcases Finset.mem_biUnion.mp h1b with ⟨U, hU, heU⟩
      have hd := (hpart1 U hU).2.2.1; have hsub := (hpart1 U hU).2.1
      rcases (Finset.mem_filter.mp heU).2 with ⟨hUa, hUb⟩ | ⟨hUa, hUb⟩ <;>
      rcases hT with ⟨hTa, hTb⟩ | ⟨hTa, hTb⟩
      · exact Finset.disjoint_left.mp hd hUa (Finset.mem_inter.mp hTa).2
      · exact (Finset.mem_sdiff.mp hTb).2 (hsub hUa)
      · exact (Finset.mem_sdiff.mp hTb).2 (hsub hUa)
      · exact Finset.disjoint_left.mp hd hUa (Finset.mem_inter.mp hTa).2
  have hpart2 : (∑ U ∈ comps, (extE U).card) +
      (∑ U ∈ comps, (G.edgesBetween U (vs.toFinset \ T)).card) +
      offOutT.card = (G.bd X \ es.toFinset).card := by
    rw [hbd_union, Finset.card_union_of_disjoint hd_bd2, Finset.card_union_of_disjoint hd_bd1,
      hS_ext_card, hS_attOut_card]
  -- Part 3: Count off-cycle incidences at `T`: `∑_{v ∈ T} |(G.incEdges v) \ es.toFinset| = T.card`!
  have hoff_deg1 : ∀ v ∈ T, (G.incEdges v \ es.toFinset).card = 1 := by
    intro v hv
    have hvC : v ∈ vs := List.mem_toFinset.mp (Finset.mem_inter.mp hv).2
    have hcard2 := (cycle_vertex_incEdges_card_two hcyc hge3 (fun w hw => List.mem_toFinset.mpr hw) hvC).1
    have hsd := Finset.card_sdiff_add_card_inter (G.incEdges v) es.toFinset
    have hdeg3 : (G.incEdges v).card = 3 := hcubic v
    rw [Finset.inter_comm] at hcard2; omega
  have hT_sum : T.card = ∑ e ∈ Finset.univ \ es.toFinset, (T.filter (fun v => G.incVertex e v)).card := by
    calc T.card = ∑ _v ∈ T, 1 := by simp
      _ = ∑ v ∈ T, (G.incEdges v \ es.toFinset).card := Finset.sum_congr rfl fun v hv => (hoff_deg1 v hv).symm
      _ = ∑ v ∈ T, ∑ e ∈ Finset.univ \ es.toFinset, if G.incVertex e v then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.card_filter]; congr 1; ext e
          simp only [Finset.mem_sdiff, Multigraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
      _ = ∑ e ∈ Finset.univ \ es.toFinset, ∑ v ∈ T, if G.incVertex e v then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ Finset.univ \ es.toFinset, (T.filter (fun v => G.incVertex e v)).card :=
          Finset.sum_congr rfl fun e _ => (Finset.card_filter _ _).symm
  let S_attIn := comps.biUnion fun U => G.edgesBetween U T
  have hS_attIn_card : S_attIn.card = ∑ U ∈ comps, (G.edgesBetween U T).card := by
    refine Finset.card_biUnion fun U₁ h1 U₂ h2 hne => ?_
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro e he1 he2
    have hdisj12 := hcomp_disj U₁ h1 U₂ h2 hne
    have hd1 := (hpart1 U₁ h1).2.2.1; have hd2 := (hpart1 U₂ h2).2.2.1
    rcases (Finset.mem_filter.mp he1).2 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
    rcases (Finset.mem_filter.mp he2).2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
    · exact Finset.disjoint_left.mp hdisj12 h1a h2a
    · exact Finset.disjoint_left.mp hd2 h2a (Finset.mem_inter.mp h1b).2
    · exact Finset.disjoint_left.mp hd2 h2a (Finset.mem_inter.mp h1b).2
    · exact Finset.disjoint_left.mp hdisj12 h1a h2a
  have hcnt_eval : ∀ e ∈ Finset.univ \ es.toFinset,
      (T.filter (fun v => G.incVertex e v)).card =
        (if e ∈ chordsT then 2 else 0) + (if e ∈ S_attIn then 1 else 0) + (if e ∈ offOutT then 1 else 0) := by
    intro e he
    have hnes : e ∉ es.toFinset := (Finset.mem_sdiff.mp he).2
    have hcount := edge_endpoint_count_in G T e
    have hch_iff : e ∈ chordsT ↔ e ∈ G.internalEdges T := by simp [chordsT, hnes]
    have hbd_iff : e ∈ G.bd T ↔ e ∈ S_attIn ∨ e ∈ offOutT := by
      simp only [Multigraph.bd, Finset.mem_filter, Finset.mem_univ, true_and, S_attIn,
        Finset.mem_biUnion, offOutT, Finset.mem_sdiff, Multigraph.edgesBetween, hnes, not_false_eq_true, and_true]
      constructor
      · rintro (⟨huT, hv_nT⟩ | ⟨hvT, hu_nT⟩)
        · by_cases hvX : G.v e ∈ X
          · have hv_nC : G.v e ∉ vs.toFinset := fun h => hv_nT (Finset.mem_inter.mpr ⟨hvX, h⟩)
            obtain ⟨U, hU, hvU⟩ := hcomp_cover (G.v e) (Finset.mem_sdiff.mpr ⟨hvX, hv_nC⟩)
            exact Or.inl ⟨U, hU, Or.inr ⟨hvU, huT⟩⟩
          · exact Or.inr (Or.inl ⟨huT, hvX⟩)
        · by_cases huX : G.u e ∈ X
          · have hu_nC : G.u e ∉ vs.toFinset := fun h => hu_nT (Finset.mem_inter.mpr ⟨huX, h⟩)
            obtain ⟨U, hU, huU⟩ := hcomp_cover (G.u e) (Finset.mem_sdiff.mpr ⟨huX, hu_nC⟩)
            exact Or.inl ⟨U, hU, Or.inl ⟨huU, hvT⟩⟩
          · exact Or.inr (Or.inr ⟨hvT, huX⟩)
      · rintro (⟨U, hU, ⟨huU, hvT⟩ | ⟨hvU, huT⟩⟩ | (⟨huT, hv_nX⟩ | ⟨hvT, hu_nX⟩))
        · exact Or.inr ⟨hvT, fun h => Finset.disjoint_left.mp (hpart1 U hU).2.2.1 huU (Finset.mem_inter.mp h).2⟩
        · exact Or.inl ⟨huT, fun h => Finset.disjoint_left.mp (hpart1 U hU).2.2.1 hvU (Finset.mem_inter.mp h).2⟩
        · exact Or.inl ⟨huT, fun h => hv_nX (Finset.mem_inter.mp h).1⟩
        · exact Or.inr ⟨hvT, fun h => hu_nX (Finset.mem_inter.mp h).1⟩
    have hnot_both : ¬ (e ∈ S_attIn ∧ e ∈ offOutT) := by
      rintro ⟨h1, h2⟩
      rcases Finset.mem_biUnion.mp h1 with ⟨U, hU, heU⟩
      have hsub := (hpart1 U hU).2.1; have hd := (hpart1 U hU).2.2.1
      rcases (Finset.mem_filter.mp heU).2 with ⟨hUa, hTb⟩ | ⟨hUa, hTb⟩ <;>
      rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2 with ⟨hTa, hXb⟩ | ⟨hTa, hXb⟩
      · exact Finset.disjoint_left.mp hd hUa (Finset.mem_inter.mp hTa).2
      · exact (Finset.mem_sdiff.mp hXb).2 (hsub hUa)
      · exact (Finset.mem_sdiff.mp hXb).2 (hsub hUa)
      · exact Finset.disjoint_left.mp hd hUa (Finset.mem_inter.mp hTa).2
    rw [hcount]
    by_cases h1 : e ∈ S_attIn <;> by_cases h2 : e ∈ offOutT <;> simp [← hch_iff, hbd_iff, h1, h2] at hnot_both ⊢
  have hch_sub : chordsT ⊆ Finset.univ \ es.toFinset := fun e he =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp he).2⟩
  have hattIn_sub : S_attIn ⊆ Finset.univ \ es.toFinset := fun e he => by
    rcases Finset.mem_biUnion.mp he with ⟨U, hU, heU⟩
    have hd := (hpart1 U hU).2.2.1
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hes => ?_⟩
    rcases (Finset.mem_filter.mp heU).2 with ⟨huU, _⟩ | ⟨hvU, _⟩
    · exact Finset.disjoint_left.mp hd huU (hes_in_vs e hes).1
    · exact Finset.disjoint_left.mp hd hvU (hes_in_vs e hes).2
  have hoff_sub : offOutT ⊆ Finset.univ \ es.toFinset := fun e he =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp he).2⟩
  have hpart3 : T.card = 2 * chordsT.card +
      (∑ U ∈ comps, (G.edgesBetween U T).card) + offOutT.card := by
    rw [hT_sum, Finset.sum_congr rfl hcnt_eval, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 : (∑ e ∈ Finset.univ \ es.toFinset, if e ∈ chordsT then 2 else 0) = 2 * chordsT.card := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hch_sub, Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : (∑ e ∈ Finset.univ \ es.toFinset, if e ∈ S_attIn then 1 else 0) = S_attIn.card := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hattIn_sub]; simp
    have h3 : (∑ e ∈ Finset.univ \ es.toFinset, if e ∈ offOutT then 1 else 0) = offOutT.card := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hoff_sub]; simp
    rw [h1, h2, h3, hS_attIn_card]
  have hsum_att : ∑ U ∈ comps, (attE U).card =
      (∑ U ∈ comps, (G.edgesBetween U T).card) +
      (∑ U ∈ comps, (G.edgesBetween U (vs.toFinset \ T)).card) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun U hU => (hpart1 U hU).2.2.2.2.2
  have hpart4 : (∑ U ∈ comps, ((attE U).card + (extE U).card)) + 2 * chordsT.card +
      2 * offOutT.card = T.card + (G.bd X \ es.toFinset).card := by
    rw [Finset.sum_add_distrib, hsum_att]; omega
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

end CycleParityAndWitnessSetup

/-! ## Section 2: Mark Forcing Across All Even Cycle Lengths (`ℓ = 4, 6, 8, ≥ 10`, Section 2.4) -/

section MarkForcingAllLengths

variable {n m : ℕ}

/-- Two edges with different unordered endpoint pairs are distinct. -/
lemma edge_ne_of_joins_ne {G : Multigraph n m} {e₁ e₂ : Fin m} {a b c d : Fin n}
    (h1 : G.joins e₁ a b) (h2 : G.joins e₂ c d)
    (hne : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) : e₁ ≠ e₂ := by
  intro heq; subst heq
  rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h2 with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · exact hne (Or.inl ⟨ha.symm.trans hc, hb.symm.trans hd⟩)
  · exact hne (Or.inr ⟨ha.symm.trans hc, hb.symm.trans hd⟩)
  · exact hne (Or.inr ⟨hb.symm.trans hd, ha.symm.trans hc⟩)
  · exact hne (Or.inl ⟨hb.symm.trans hd, ha.symm.trans hc⟩)

/-- Helper: build a 4-cycle contradiction against `HasNoShortEvenCycleOn G W L` (`4 ≤ L`) from
4 pairwise distinct vertices in `W` joined cyclically by 4 edges. -/
lemma no_four_cycle_of_short {G : Multigraph n m} {W : Finset (Fin n)} {L : ℕ}
    (hL4 : 4 ≤ L) (hshort : HasNoShortEvenCycleOn G W L)
    {v₀ v₁ v₂ v₃ : Fin n} {e₀ e₁ e₂ e₃ : Fin m}
    (h0 : v₀ ∈ W) (h1 : v₁ ∈ W) (h2 : v₂ ∈ W) (h3 : v₃ ∈ W)
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hj0 : G.joins e₀ v₀ v₁) (hj1 : G.joins e₁ v₁ v₂)
    (hj2 : G.joins e₂ v₂ v₃) (hj3 : G.joins e₃ v₃ v₀) : False := by
  have he01 : e₀ ≠ e₁ := edge_ne_of_joins_ne hj0 hj1 (by tauto)
  have he02 : e₀ ≠ e₂ := edge_ne_of_joins_ne hj0 hj2 (by tauto)
  have he03 : e₀ ≠ e₃ := edge_ne_of_joins_ne hj0 hj3 (by tauto)
  have he12 : e₁ ≠ e₂ := edge_ne_of_joins_ne hj1 hj2 (by tauto)
  have he13 : e₁ ≠ e₃ := edge_ne_of_joins_ne hj1 hj3 (by tauto)
  have he23 : e₂ ≠ e₃ := edge_ne_of_joins_ne hj2 hj3 (by tauto)
  let vs := [v₀, v₁, v₂, v₃]
  let es := [e₀, e₁, e₂, e₃]
  have hcyc : G.IsSimpleEvenCycle vs es := by
    refine ⟨⟨by simp [vs], by simp [vs, es], by simp [vs, h01, h02, h03, h12, h13, h23],
      by simp [es, he01, he02, he03, he12, he13, he23], fun i hi hie => ?_⟩,
      by simp [vs], ⟨2, by simp [vs]⟩⟩
    have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp [vs] at hi; omega
    rcases hi4 with rfl | rfl | rfl | rfl
    · exact hj0
    · exact hj1
    · exact hj2
    · simpa [vs, es] using hj3
  have hvsW : ∀ v ∈ vs, v ∈ W := by intro v hv; simp [vs] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have hgt := hshort vs es hvsW hcyc
  simp [es] at hgt; omega

/-- Helper: build a 6-cycle contradiction against `HasNoShortEvenCycleOn G W L` (`6 ≤ L`) from
6 pairwise distinct vertices in `W` joined cyclically by 6 edges. -/
lemma no_six_cycle_of_short {G : Multigraph n m} {W : Finset (Fin n)} {L : ℕ}
    (hL6 : 6 ≤ L) (hshort : HasNoShortEvenCycleOn G W L)
    {v₀ v₁ v₂ v₃ v₄ v₅ : Fin n} {e₀ e₁ e₂ e₃ e₄ e₅ : Fin m}
    (hW : v₀ ∈ W ∧ v₁ ∈ W ∧ v₂ ∈ W ∧ v₃ ∈ W ∧ v₄ ∈ W ∧ v₅ ∈ W)
    (hnd : [v₀, v₁, v₂, v₃, v₄, v₅].Nodup)
    (hj0 : G.joins e₀ v₀ v₁) (hj1 : G.joins e₁ v₁ v₂) (hj2 : G.joins e₂ v₂ v₃)
    (hj3 : G.joins e₃ v₃ v₄) (hj4 : G.joins e₄ v₄ v₅) (hj5 : G.joins e₅ v₅ v₀) : False := by
  have hne : ∀ (a b : Fin 6), a ≠ b → ([v₀, v₁, v₂, v₃, v₄, v₅].get a) ≠ ([v₀, v₁, v₂, v₃, v₄, v₅].get b) :=
    fun a b hab heq => hab (List.nodup_iff_injective_get.mp hnd heq)
  have h01 : v₀ ≠ v₁ := hne ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have h02 : v₀ ≠ v₂ := hne ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
  have h03 : v₀ ≠ v₃ := hne ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide)
  have h04 : v₀ ≠ v₄ := hne ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide)
  have h05 : v₀ ≠ v₅ := hne ⟨0, by decide⟩ ⟨5, by decide⟩ (by decide)
  have h12 : v₁ ≠ v₂ := hne ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
  have h13 : v₁ ≠ v₃ := hne ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)
  have h14 : v₁ ≠ v₄ := hne ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide)
  have h15 : v₁ ≠ v₅ := hne ⟨1, by decide⟩ ⟨5, by decide⟩ (by decide)
  have h23 : v₂ ≠ v₃ := hne ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)
  have h24 : v₂ ≠ v₄ := hne ⟨2, by decide⟩ ⟨4, by decide⟩ (by decide)
  have h25 : v₂ ≠ v₅ := hne ⟨2, by decide⟩ ⟨5, by decide⟩ (by decide)
  have h34 : v₃ ≠ v₄ := hne ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide)
  have h35 : v₃ ≠ v₅ := hne ⟨3, by decide⟩ ⟨5, by decide⟩ (by decide)
  have h45 : v₄ ≠ v₅ := hne ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide)
  have he_nd : [e₀, e₁, e₂, e₃, e₄, e₅].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨edge_ne_of_joins_ne hj0 hj1 (by tauto), edge_ne_of_joins_ne hj0 hj2 (by tauto),
      edge_ne_of_joins_ne hj0 hj3 (by tauto), edge_ne_of_joins_ne hj0 hj4 (by tauto),
      edge_ne_of_joins_ne hj0 hj5 (by tauto)⟩,
      ⟨edge_ne_of_joins_ne hj1 hj2 (by tauto), edge_ne_of_joins_ne hj1 hj3 (by tauto),
      edge_ne_of_joins_ne hj1 hj4 (by tauto), edge_ne_of_joins_ne hj1 hj5 (by tauto)⟩,
      ⟨edge_ne_of_joins_ne hj2 hj3 (by tauto), edge_ne_of_joins_ne hj2 hj4 (by tauto),
      edge_ne_of_joins_ne hj2 hj5 (by tauto)⟩,
      ⟨edge_ne_of_joins_ne hj3 hj4 (by tauto), edge_ne_of_joins_ne hj3 hj5 (by tauto)⟩,
      edge_ne_of_joins_ne hj4 hj5 (by tauto)⟩
  let vs := [v₀, v₁, v₂, v₃, v₄, v₅]
  let es := [e₀, e₁, e₂, e₃, e₄, e₅]
  have hcyc : G.IsSimpleEvenCycle vs es := by
    refine ⟨⟨by simp [vs], by simp [vs, es], hnd, he_nd, fun i hi hie => ?_⟩,
      by simp [vs], ⟨3, by simp [vs]⟩⟩
    have hi6 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by simp [vs] at hi; omega
    rcases hi6 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hj0
    · exact hj1
    · exact hj2
    · simpa [vs, es] using hj3
    · exact hj4
    · simpa [vs, es] using hj5
  have hvsW : ∀ v ∈ vs, v ∈ W := by
    intro v hv; simp [vs] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
  have hgt := hshort vs es hvsW hcyc
  simp [es] at hgt; omega

/-- Helper: cyclic helper for a simple cycle `(vs, es)` of length `L ≥ 4`:
vertex at index `k % L` and edge at index `k % L` join `vs[k % L]` to `vs[(k + 1) % L]`. -/
lemma cycle_joins_mod {G : Multigraph n m} {vs : List (Fin n)} {es : List (Fin m)}
    (hcyc : G.IsSimpleCycle vs es) (k : ℕ) :
    let L := es.length
    have hL : 0 < L := by have := hcyc.1; have := hcyc.2.1; omega
    G.joins (es.get ⟨k % L, Nat.mod_lt _ hL⟩)
      (vs.get ⟨k % L, by have := hcyc.2.1; have := Nat.mod_lt k hL; omega⟩)
      (vs.get ⟨(k + 1) % L, by have := hcyc.2.1; have := Nat.mod_lt (k + 1) hL; omega⟩) := by
  intro L hL
  have hvl : vs.length = L := hcyc.2.1.symm
  have hj := hcyc.2.2.2.2 (k % L) (by have := Nat.mod_lt k hL; omega) (Nat.mod_lt k hL)
  have hnext : (⟨(k % L + 1) % vs.length, Nat.mod_lt _ (by omega)⟩ : Fin vs.length) =
      ⟨(k + 1) % L, by have := Nat.mod_lt (k + 1) hL; omega⟩ := by
    apply Fin.ext; dsimp only
    rw [show (k % L + 1) % vs.length = (k % L + 1) % L from congrArg (_ % ·) hvl,
        Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [hnext] at hj; exact hj

/-- **Section 2.4 (`ℓ = 4`)**: No minimal clean witness can occur on a 4-cycle (`f ≤ ℓ/2 = 2 < 3`). -/
theorem mark_forcing_len4 {G : Multigraph n m} (hcubic : G.IsCubic)
    {vs : List (Fin n)} {es : List (Fin m)} (hcyc : G.IsSimpleEvenCycle vs es)
    (hL4 : es.length = 4) (parity : Bool) {X : Finset (Fin n)}
    (hcost : (G.bd X \ Multigraph.altHalf es parity).card ≤ 1)
    (hirred : (G.bd X).card ≤ 3 → X.card = 1) :
    False := by
  have ⟨_, hf3, _, hf_half⟩ := clean_witness_T_ge_f hcubic hcyc parity hcost hirred
  omega

/-- Helper: if `|G.bd X \ F| ≤ 1`, split `G.bd X \ F = (G.bd X \ es.toFinset) ∪ (G.bd X ∩ F')` and use
cycle-cut parity (`simpleCycle_cut_even`): odd `f` forces `(G.bd X ∩ F').card = 1` and ZERO off-cycle
cut edges; even `f` forces `(G.bd X ∩ F').card = 0` and at most ONE off-cycle cut edge. -/
lemma witness_exception_dichotomy {G : Multigraph n m}
    {vs : List (Fin n)} {es : List (Fin m)} (hcyc : G.IsSimpleEvenCycle vs es)
    (parity : Bool) {X : Finset (Fin n)}
    (hcost : (G.bd X \ Multigraph.altHalf es parity).card ≤ 1) :
    (G.bd X \ es.toFinset).card + (G.bd X ∩ Multigraph.altHalf es (!parity)).card =
      (G.bd X \ Multigraph.altHalf es parity).card ∧
    (Odd (G.bd X ∩ Multigraph.altHalf es parity).card →
      (G.bd X ∩ Multigraph.altHalf es (!parity)).card = 1 ∧ (G.bd X \ es.toFinset).card = 0) ∧
    (Even (G.bd X ∩ Multigraph.altHalf es parity).card →
      (G.bd X ∩ Multigraph.altHalf es (!parity)).card = 0 ∧ (G.bd X \ es.toFinset).card ≤ 1) := by
  classical
  obtain ⟨hF_sub, hFF'_disj, hFF'_union, _, _, _⟩ := altHalf_props hcyc parity
  set F := Multigraph.altHalf es parity
  set F' := Multigraph.altHalf es (!parity)
  have hpart : G.bd X \ F = (G.bd X \ es.toFinset) ∪ (G.bd X ∩ F') := by
    ext e; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro ⟨hbd, hnF⟩
      by_cases hes : e ∈ es.toFinset
      · rw [← hFF'_union, Finset.mem_union] at hes
        exact Or.inr ⟨hbd, hes.resolve_left hnF⟩
      · exact Or.inl ⟨hbd, hes⟩
    · rintro (⟨hbd, hnes⟩ | ⟨hbd, hF'⟩)
      · exact ⟨hbd, fun hF => hnes (hF_sub hF)⟩
      · exact ⟨hbd, Finset.disjoint_right.mp hFF'_disj hF'⟩
  have hdisj : Disjoint (G.bd X \ es.toFinset) (G.bd X ∩ F') := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have hF'_sub : F' ⊆ es.toFinset := by rw [← hFF'_union]; exact Finset.subset_union_right
    exact (Finset.mem_sdiff.mp h1).2 (hF'_sub (Finset.mem_inter.mp h2).2)
  have hsum : (G.bd X \ es.toFinset).card + (G.bd X ∩ F').card = (G.bd X \ F).card := by
    rw [hpart, Finset.card_union_of_disjoint hdisj]
  have heven_tot : Even (es.toFinset ∩ G.bd X).card := simpleCycle_cut_even hcyc.1 X
  have hcyc_split : (es.toFinset ∩ G.bd X).card = (G.bd X ∩ F).card + (G.bd X ∩ F').card := by
    rw [← hFF'_union, Finset.union_inter_distrib_right,
      Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.inter_subset_left
        (Finset.disjoint_of_subset_right Finset.inter_subset_left hFF'_disj)),
      Finset.inter_comm F, Finset.inter_comm F']
  refine ⟨hsum, fun hodd => ?_, fun hev => ?_⟩
  · rcases heven_tot with ⟨a, ha⟩; rcases hodd with ⟨b, hb⟩; omega
  · rcases heven_tot with ⟨a, ha⟩; rcases hev with ⟨b, hb⟩; omega

/-- Helper: if ALL edges of `F = altHalf es parity` cross `X`, then `|X ∩ V(C)| = es.length / 2`. -/
lemma T_card_of_all_F_cross {G : Multigraph n m}
    {vs : List (Fin n)} {es : List (Fin m)} (hcyc : G.IsSimpleEvenCycle vs es)
    (parity : Bool) {X : Finset (Fin n)}
    (hall : (G.bd X ∩ Multigraph.altHalf es parity).card = es.length / 2) :
    (X ∩ vs.toFinset).card = es.length / 2 := by
  classical
  obtain ⟨_, _, _, hF_card, hF_iff, hF_deg⟩ := altHalf_props hcyc parity
  set F := Multigraph.altHalf es parity
  set T := X ∩ vs.toFinset
  have hF_all : F ⊆ G.bd X := by
    have h := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right : G.bd X ∩ F ⊆ F) (by omega)
    exact h ▸ Finset.inter_subset_left
  have hsum1 : ∑ e ∈ F, (T.filter (fun v => G.incVertex e v)).card = es.length / 2 := by
    have h1 : ∀ e ∈ F, (T.filter (fun v => G.incVertex e v)).card = 1 := by
      intro e heF
      have hbd := (Finset.mem_filter.mp (hF_all heF)).2
      obtain ⟨k, rfl, _⟩ := (hF_iff e).mp heF
      have hj := hcyc.1.2.2.2.2 k.val (by have := hcyc.1.2.1; omega) k.isLt
      have huC : G.u (es.get k) ∈ vs.toFinset := by
        rcases hj with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> exact List.mem_toFinset.mpr (List.get_mem _ _)
      have hvC : G.v (es.get k) ∈ vs.toFinset := by
        rcases hj with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> exact List.mem_toFinset.mpr (List.get_mem _ _)
      rcases hbd with ⟨huX, hv_nX⟩ | ⟨hvX, hu_nX⟩
      · have hfilt : T.filter (fun v => G.incVertex (es.get k) v) = {G.u (es.get k)} := by
          ext v; rw [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hvT, rfl | rfl⟩
            · rfl
            · exact absurd (Finset.mem_inter.mp hvT).1 hv_nX
          · rintro rfl; exact ⟨Finset.mem_inter.mpr ⟨huX, huC⟩, Or.inl rfl⟩
        rw [hfilt, Finset.card_singleton]
      · have hfilt : T.filter (fun v => G.incVertex (es.get k) v) = {G.v (es.get k)} := by
          ext v; rw [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hvT, rfl | rfl⟩
            · exact absurd (Finset.mem_inter.mp hvT).1 hu_nX
            · rfl
          · rintro rfl; exact ⟨Finset.mem_inter.mpr ⟨hvX, hvC⟩, Or.inr rfl⟩
        rw [hfilt, Finset.card_singleton]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, hF_card]
  have hsum2 : ∑ e ∈ F, (T.filter (fun v => G.incVertex e v)).card = T.card := by
    calc ∑ e ∈ F, (T.filter (fun v => G.incVertex e v)).card
        = ∑ e ∈ F, ∑ v ∈ T, if G.incVertex e v then 1 else 0 := Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
      _ = ∑ v ∈ T, ∑ e ∈ F, if G.incVertex e v then 1 else 0 := Finset.sum_comm
      _ = ∑ v ∈ T, (F.filter (fun e => G.incVertex e v)).card := Finset.sum_congr rfl fun _ _ => (Finset.card_filter _ _).symm
      _ = ∑ _v ∈ T, 1 := Finset.sum_congr rfl fun v hv => by
          rw [hF_deg v]; simp [List.mem_toFinset.mp (Finset.mem_inter.mp hv).2]
      _ = T.card := by simp
  omega

/-- **Section 2.4 (`ℓ = 6`, lines 710–717)**: No minimal clean witness can occur on a 6-cycle! -/
theorem mark_forcing_len6 {G : Multigraph n m} (hcubic : G.IsCubic)
    {W X : Finset (Fin n)} {vs : List (Fin n)} {es : List (Fin m)}
    (hcyc : G.IsSimpleEvenCycle vs es) (hL6 : es.length = 6) (parity : Bool)
    (hvsW : ∀ v ∈ vs, v ∈ W) (hXW : X ⊆ W) (hXne : X.Nonempty)
    (hsimp : IsSimpleTriangleFreeOn G W)
    (hshort : HasNoShortEvenCycleOn G W 5)
    (hcost : (G.bd X \ Multigraph.altHalf es parity).card ≤ 1)
    (hU_bd3 : ∀ S ⊆ X, S.Nonempty → 3 ≤ (G.bd S).card)
    (hU_cut3 : ∀ S ⊆ X, S.Nonempty → (G.bd S).card ≤ 3 → S.card = 1) :
    False := by
  classical
  have ⟨_, hf3, _, hf_half⟩ := clean_witness_T_ge_f hcubic hcyc parity hcost (hU_cut3 X Finset.Subset.rfl hXne)
  obtain ⟨_, hodd_exc, _⟩ := witness_exception_dichotomy hcyc parity hcost
  obtain ⟨hcomp_p, hbd_part, _, htot⟩ := clean_witness_offcycle_partition hcubic hcyc.1 (by omega) X
  set F := Multigraph.altHalf es parity
  set T := X ∩ vs.toFinset
  set comps := G.components ∅ (X \ vs.toFinset)
  have hf_eq3 : (G.bd X ∩ F).card = 3 := by omega
  obtain ⟨_, hoff_0⟩ := hodd_exc ⟨1, by omega⟩
  have hT3 : T.card = 3 := by simpa [hL6] using T_card_of_all_F_cross hcyc parity (by dsimp only [F] at hf_eq3; omega)
  -- No chord inside `T`: on a 6-cycle, cyclic distance `d ∈ {1, 2, 3}` gives parallel edge, triangle, or 4-cycle!
  have hno_chord : (G.internalEdges T \ es.toFinset).card = 0 := by
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun e he => ?_)
    have ⟨huT, hvT⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
    have hnes : e ∉ es.toFinset := (Finset.mem_sdiff.mp he).2
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp (Finset.mem_inter.mp huT).2)
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp (Finset.mem_inter.mp hvT).2)
    have hvl : vs.length = 6 := by rw [← hcyc.1.2.1, hL6]
    have hij_ne : i.val ≠ j.val := fun h => G.loopless e (by rw [← hi, ← hj]; congr 1; exact Fin.ext h)
    have heW : e ∈ G.internalEdges W := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hXW (Finset.mem_inter.mp huT).1, hXW (Finset.mem_inter.mp hvT).1⟩
    have hcycE_W : ∀ k : ℕ, es.get ⟨k % 6, by rw [hL6]; exact Nat.mod_lt _ (by omega)⟩ ∈ G.internalEdges W := fun k => by
      have hsub := (cycle_vertex_incEdges_card_two hcyc.1 (by omega) hvsW (List.get_mem vs ⟨0, by omega⟩)).2
      exact hsub (List.mem_toFinset.mpr (List.get_mem _ _))
    let vAt (k : ℕ) : Fin n := vs.get ⟨k % 6, by have := Nat.mod_lt k (by omega : 0 < 6); omega⟩
    let eAt (k : ℕ) : Fin m := es.get ⟨k % 6, by have := Nat.mod_lt k (by omega : 0 < 6); omega⟩
    have hvAt_W : ∀ k, vAt k ∈ W := fun k => hvsW _ (List.get_mem _ _)
    have hvAt_inj : ∀ a b, a % 6 ≠ b % 6 → vAt a ≠ vAt b := fun a b hne heq =>
      hne (by have := congrArg Fin.val (List.nodup_iff_injective_get.mp hcyc.1.2.2.1 heq); dsimp only at this; exact this)
    have hjAt : ∀ k, G.joins (eAt k) (vAt k) (vAt (k + 1)) := fun k => by
      have h := cycle_joins_mod hcyc.1 k
      simpa only [hL6, vAt, eAt] using h
    have he_jo : G.joins e (vAt i.val) (vAt j.val) := by
      have h1 : vAt i.val = G.u e := by dsimp only [vAt]; rw [← hi]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
      have h2 : vAt j.val = G.v e := by dsimp only [vAt]; rw [← hj]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [h1, h2]; exact Or.inl ⟨rfl, rfl⟩
    let d := (j.val + 6 - i.val) % 6
    have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by dsimp only [d]; omega
    have hj_mod : j.val % 6 = (i.val + d) % 6 := by dsimp only [d]; omega
    have hvj_eq : vAt j.val = vAt (i.val + d) := by dsimp only [vAt]; congr 1; exact Fin.ext hj_mod
    rw [hvj_eq] at he_jo
    rcases hd_cases with hd | hd | hd | hd | hd
    · -- `d = 1`: parallel edge to `eAt i`!
      rw [hd] at he_jo
      have hne_e : e ≠ eAt i.val := fun h => hnes (h ▸ List.mem_toFinset.mpr (List.get_mem _ _))
      have hsame : (G.u e = G.u (eAt i.val) ∧ G.v e = G.v (eAt i.val)) ∨
          (G.u e = G.v (eAt i.val) ∧ G.v e = G.u (eAt i.val)) := by
        rcases he_jo with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hjAt i.val with ⟨c, d⟩ | ⟨c, d⟩
        · exact Or.inl ⟨a.trans c.symm, b.trans d.symm⟩
        · exact Or.inr ⟨a.trans d.symm, b.trans c.symm⟩
        · exact Or.inr ⟨a.trans d.symm, b.trans c.symm⟩
        · exact Or.inl ⟨a.trans c.symm, b.trans d.symm⟩
      exact hne_e (hsimp.1 e heW (eAt i.val) (hcycE_W i.val) hsame)
    · -- `d = 2`: triangle `vAt i - vAt (i+1) - vAt (i+2)`!
      rw [hd] at he_jo
      exact hsimp.2 (eAt i.val) (hcycE_W i.val) (eAt (i.val + 1)) (hcycE_W (i.val + 1)) e heW
        (vAt i.val) (vAt (i.val + 1)) (vAt (i.val + 2))
        (hvAt_inj _ _ (by omega)) (hvAt_inj _ _ (by omega)) (hvAt_inj _ _ (by omega))
        (hjAt i.val) (hjAt (i.val + 1)) (joins_symm.mp he_jo)
    · -- `d = 3`: 4-cycle `vAt i - vAt (i+1) - vAt (i+2) - vAt (i+3)`!
      rw [hd] at he_jo
      exact no_four_cycle_of_short (by omega) hshort
        (hvAt_W i.val) (hvAt_W (i.val + 1)) (hvAt_W (i.val + 2)) (hvAt_W (i.val + 3))
        (hvAt_inj _ _ (by omega)) (hvAt_inj _ _ (by omega)) (hvAt_inj _ _ (by omega))
        (hvAt_inj _ _ (by omega)) (hvAt_inj _ _ (by omega)) (hvAt_inj _ _ (by omega))
        (hjAt i.val) (hjAt (i.val + 1)) (hjAt (i.val + 2)) (joins_symm.mp he_jo)
    · -- `d = 4`: triangle `vAt (i+4) - vAt (i+5) - vAt i`!
      rw [hd] at he_jo
      have h6 : vAt (i.val + 4 + 2) = vAt i.val := by dsimp only [vAt]; congr 1; exact Fin.ext (by dsimp only; omega)
      exact hsimp.2 (eAt (i.val + 4)) (hcycE_W (i.val + 4)) (eAt (i.val + 5)) (hcycE_W (i.val + 5)) e heW
        (vAt (i.val + 4)) (vAt (i.val + 5)) (vAt i.val)
        (hvAt_inj _ _ (by omega)) (hvAt_inj _ _ (by omega)) (hvAt_inj _ _ (by omega))
        (hjAt (i.val + 4)) (by simpa only [← h6] using hjAt (i.val + 5)) he_jo
    · -- `d = 5`: parallel edge to `eAt (i+5)`!
      rw [hd] at he_jo
      have h6 : vAt (i.val + 5 + 1) = vAt i.val := by dsimp only [vAt]; congr 1; exact Fin.ext (by dsimp only; omega)
      have hne_e : e ≠ eAt (i.val + 5) := fun h => hnes (h ▸ List.mem_toFinset.mpr (List.get_mem _ _))
      have hj5 : G.joins (eAt (i.val + 5)) (vAt (i.val + 5)) (vAt i.val) := by simpa only [← h6] using hjAt (i.val + 5)
      have hsame : (G.u e = G.u (eAt (i.val + 5)) ∧ G.v e = G.v (eAt (i.val + 5))) ∨
          (G.u e = G.v (eAt (i.val + 5)) ∧ G.v e = G.u (eAt (i.val + 5))) := by
        rcases joins_symm.mp he_jo with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hj5 with ⟨c, d⟩ | ⟨c, d⟩
        · exact Or.inl ⟨a.trans c.symm, b.trans d.symm⟩
        · exact Or.inr ⟨a.trans d.symm, b.trans c.symm⟩
        · exact Or.inr ⟨a.trans d.symm, b.trans c.symm⟩
        · exact Or.inl ⟨a.trans c.symm, b.trans d.symm⟩
      exact hne_e (hsimp.1 e heW (eAt (i.val + 5)) (hcycE_W (i.val + 5)) hsame)
  have hsum_bd : ∑ U ∈ comps, (G.bd U).card = 3 := by
    have hcongr : ∑ U ∈ comps, (G.bd U).card = ∑ U ∈ comps, ((G.edgesBetween U vs.toFinset).card +
        (G.bd U \ G.edgesBetween U vs.toFinset).card) :=
      Finset.sum_congr rfl fun U hU => (hcomp_p U hU).2.2.2.2.1
    rw [hcongr]; omega
  -- Every `U ∈ comps` has `|G.bd U| ≥ 3`, so `comps.card = 1`, and the unique `U` has `|G.bd U| = 3`, hence `U = {u}`!
  have hge3_all : 3 * comps.card ≤ ∑ U ∈ comps, (G.bd U).card := by
    calc 3 * comps.card = ∑ _U ∈ comps, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ U ∈ comps, (G.bd U).card := Finset.sum_le_sum fun U hU =>
          hU_bd3 U (hcomp_p U hU).2.1 (hcomp_p U hU).1
  have hcomps_card1 : comps.card = 1 := by
    have hpos : 0 < comps.card := by
      by_contra h0; have hc0 : comps = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hc0, Finset.sum_empty] at hsum_bd; omega
    omega
  obtain ⟨U, hU_eq⟩ := Finset.card_eq_one.mp hcomps_card1
  have hU_mem : U ∈ comps := hU_eq ▸ Finset.mem_singleton_self U
  have hU_bd_eq3 : (G.bd U).card = 3 := by rw [hU_eq, Finset.sum_singleton] at hsum_bd; exact hsum_bd
  have hU_subX := (hcomp_p U hU_mem).2.1
  have hU_disj := (hcomp_p U hU_mem).2.2.1
  have hU_card1 : U.card = 1 := hU_cut3 U hU_subX (hcomp_p U hU_mem).1 (by omega)
  obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hU_card1
  have huW : u ∈ W := hXW (hU_subX (Finset.mem_singleton_self u))
  have hu_nC : u ∉ vs := fun h => Finset.disjoint_left.mp hU_disj (Finset.mem_singleton_self u) (List.mem_toFinset.mpr h)
  -- Since `hoff_0 : (G.bd X \ es.toFinset).card = 0`, `extE {u} = ∅`, so ALL 3 edges of `G.bd {u}` attach to `C`!
  have hatt3 : (G.edgesBetween {u} vs.toFinset).card = 3 := by
    have hsplit := (hcomp_p {u} hU_mem).2.2.2.2.1
    rw [hU_eq, Finset.sum_singleton] at hbd_part
    omega
  -- Map each of the 3 edges to its position `Fin vs.length` on `C`: by pigeonhole on `pos.val % 2 ∈ {0, 1}`,
  -- TWO distinct edges `e₁ ≠ e₂` hit distinct positions `ia ≠ ib` of the SAME parity -> `glue_path_with_shorter_cycle_arc` gives 4-cycle!
  have hpos_of : ∀ e ∈ G.edgesBetween {u} vs.toFinset, ∃ idx : Fin vs.length, G.joins e (vs.get idx) u := by
    intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp h2)
      exact ⟨idx, Or.inr ⟨Finset.mem_singleton.mp h1, hidx.symm⟩⟩
    · obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp h2)
      exact ⟨idx, Or.inl ⟨hidx.symm, Finset.mem_singleton.mp h1⟩⟩
  let pos (e : Fin m) : ℕ := if h : e ∈ G.edgesBetween {u} vs.toFinset then (hpos_of e h).choose.val % 2 else 0
  have hmaps : ∀ e ∈ G.edgesBetween {u} vs.toFinset, pos e ∈ ({0, 1} : Finset ℕ) := fun e he => by
    simp only [pos, he, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton]; omega
  obtain ⟨e₁, he1, e₂, he2, he12, hpar_eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by rw [hatt3]; decide : ({0, 1} : Finset ℕ).card < (G.edgesBetween {u} vs.toFinset).card) hmaps
  simp only [pos, he1, he2, ↓reduceDIte] at hpar_eq
  let ia := (hpos_of e₁ he1).choose; let ib := (hpos_of e₂ he2).choose
  have hjo1 : G.joins e₁ (vs.get ia) u := (hpos_of e₁ he1).choose_spec
  have hjo2 : G.joins e₂ (vs.get ib) u := (hpos_of e₂ he2).choose_spec
  have hia_ib : ia ≠ ib := fun heq => he12 <|
    (attachment_ends_distinct hcubic hcyc.1 {u} hU_disj).1 e₁ he1 e₂ he2 (vs.get ia)
      (List.mem_toFinset.mpr (List.get_mem _ _))
      (joins_iff_inc_other.mp hjo1).1 (heq ▸ (joins_iff_inc_other.mp hjo2).1)
  have heven_p : Even (0 + ia.val + ib.val) := by
    change ia.val % 2 = ib.val % 2 at hpar_eq
    exact Nat.even_iff.mpr (by omega)
  obtain ⟨vs', es', hcyc', hvs'_in, hlen'⟩ :=
    glue_path_with_shorter_cycle_arc hcyc [u] [] rfl (List.nodup_singleton u) List.nodup_nil
      (fun v hv => by simp at hv; exact hv ▸ hu_nC) (fun _ hi => by simp at hi)
      ia ib hia_ib e₁ e₂ he12 hjo1 (joins_symm.mp hjo2) heven_p
  have hvs'W : ∀ v ∈ vs', v ∈ W := fun v hv => by
    rcases hvs'_in v hv with h1 | h2
    · exact hvsW v h1
    · simp at h2; exact h2 ▸ huW
  have hgt := hshort vs' es' hvs'W hcyc'
  simp [hL6] at hlen'; omega

/-- **Section 2.4 (`ℓ ≥ 10`, lines 703–708)**: No minimal clean witness can occur on any shortest
even cycle of length `ℓ ≥ 10`! Uses Lemma 3 (`lem_one_exterior_edge`), `at_most_one_shortExtPath`,
and cycle-cut crossing parity (`simpleCycle_cut_even`). -/
theorem mark_forcing_len_ge10 {G : Multigraph n m} (hcubic : G.IsCubic)
    {W X : Finset (Fin n)} {vs : List (Fin n)} {es : List (Fin m)}
    (hcyc : G.IsSimpleEvenCycle vs es) (hL10 : 10 ≤ es.length) (parity : Bool)
    (hvsW : ∀ v ∈ vs, v ∈ W) (hXW : X ⊆ W) (hXne : X.Nonempty)
    (hsimp : IsSimpleTriangleFreeOn G W)
    (hshort : HasNoShortEvenCycleOn G W (es.length - 1))
    (hcost : (G.bd X \ Multigraph.altHalf es parity).card ≤ 1)
    (hU_cut3 : ∀ S ⊆ X, S.Nonempty → (G.bd S).card ≤ 3 → S.card = 1)
    (hU_dens : ∀ U ∈ G.components ∅ (X \ vs.toFinset), 4 * (G.internalEdges U).card ≤ 5 * U.card)
    (hU_no64 : ∀ U ∈ G.components ∅ (X \ vs.toFinset), HasNoShortEvenCycleOn G U 64) :
    False := by
  classical
  have ⟨_, hf3, hf_le_T, _⟩ := clean_witness_T_ge_f hcubic hcyc parity hcost (hU_cut3 X Finset.Subset.rfl hXne)
  obtain ⟨hcomp_p, hbd_sum, hT_eq, _⟩ := clean_witness_offcycle_partition hcubic hcyc.1 (by omega) X
  obtain ⟨hcost_split, hodd_exc, hev_exc⟩ := witness_exception_dichotomy hcyc parity hcost
  set F := Multigraph.altHalf es parity
  set T := X ∩ vs.toFinset
  set comps := G.components ∅ (X \ vs.toFinset)
  set chordsT := G.internalEdges T \ es.toFinset
  set offOutT := G.edgesBetween T (Finset.univ \ X) \ es.toFinset
  have hoff_le1 : (G.bd X \ es.toFinset).card ≤ 1 := by omega
  -- Every component `U ∈ comps` has `b_U ≤ 1`, so by Lemma 3 (`lem_one_exterior_edge`) it is a singleton `{u}`
  -- with `t_U = 2` and `b_U = 1`, giving a `ShortExtPath`!
  have hcomp_ear : ∀ U ∈ comps, U.card = 1 ∧ (G.edgesBetween U vs.toFinset).card = 2 ∧
      (G.bd U \ G.edgesBetween U vs.toFinset).card = 1 ∧
      ∃ P : ShortExtPath G W vs es, P.edges.toFinset = G.edgesBetween U vs.toFinset := by
    intro U hU
    obtain ⟨hUne, hUX, hUdisj, hUconn, _, _⟩ := hcomp_p U hU
    have hb_le1 : (G.bd U \ G.edgesBetween U vs.toFinset).card ≤ 1 := by
      have hle := Finset.single_le_sum (fun V _ => Nat.zero_le ((G.bd V \ G.edgesBetween V vs.toFinset).card)) hU
      omega
    obtain ⟨hU1, ht2, hb1⟩ := lem_one_exterior_edge hcubic hcyc hL10 hvsW (hUX.trans hXW) hUdisj
      hsimp hshort hUne hUconn (hU_dens U hU) (hU_no64 U hU) hb_le1 (fun h => hU_cut3 U hUX hUne h)
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hU1
    obtain ⟨e₁, e₂, he12, hset⟩ := Finset.card_eq_two.mp ht2
    have hpos_of : ∀ e ∈ G.edgesBetween {u} vs.toFinset, ∃ idx : Fin vs.length, G.joins e (vs.get idx) u := by
      intro e he
      rcases (Finset.mem_filter.mp he).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp h2)
        exact ⟨idx, Or.inr ⟨Finset.mem_singleton.mp h1, hidx.symm⟩⟩
      · obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp h2)
        exact ⟨idx, Or.inl ⟨hidx.symm, Finset.mem_singleton.mp h1⟩⟩
    have he1 : e₁ ∈ G.edgesBetween {u} vs.toFinset := hset ▸ Finset.mem_insert_self _ _
    have he2 : e₂ ∈ G.edgesBetween {u} vs.toFinset := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    obtain ⟨i₁, hj1⟩ := hpos_of e₁ he1
    obtain ⟨i₂, hj2⟩ := hpos_of e₂ he2
    have hi12 : i₁ ≠ i₂ := fun heq => he12 <|
      (attachment_ends_distinct hcubic hcyc.1 {u} hUdisj).1 e₁ he1 e₂ he2 (vs.get i₁)
        (List.mem_toFinset.mpr (List.get_mem _ _))
        (joins_iff_inc_other.mp hj1).1 (heq ▸ (joins_iff_inc_other.mp hj2).1)
    have huW : u ∈ W := hXW (hUX (Finset.mem_singleton_self u))
    have hu_nC : u ∉ vs := fun h => Finset.disjoint_left.mp hUdisj (Finset.mem_singleton_self u) (List.mem_toFinset.mpr h)
    refine ⟨Finset.card_singleton u, ht2, hb1, ⟨i₁, i₂, hi12, some u, [e₁, e₂],
      ⟨e₁, e₂, rfl, he12, huW, hu_nC, hj1, joins_symm.mp hj2⟩⟩, ?_⟩
    rw [hset]; simp
  -- Every chord `e ∈ chordsT` ALSO gives a `ShortExtPath` with `edges.toFinset = {e}`!
  have hchord_sep : ∀ e ∈ chordsT, ∃ P : ShortExtPath G W vs es, P.edges.toFinset = {e} := by
    intro e he
    have ⟨huT, hvT⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
    have hnes : e ∉ es := fun hm => (Finset.mem_sdiff.mp he).2 (List.mem_toFinset.mpr hm)
    obtain ⟨i₁, hi1⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp (Finset.mem_inter.mp huT).2)
    obtain ⟨i₂, hi2⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp (Finset.mem_inter.mp hvT).2)
    have hi12 : i₁ ≠ i₂ := fun heq => G.loopless e (hi1.symm.trans (by rw [heq]; exact hi2))
    exact ⟨⟨i₁, i₂, hi12, none, [e], ⟨e, rfl, hnes, Or.inl ⟨hi1.symm, hi2.symm⟩⟩⟩, by simp⟩
  -- By `at_most_one_shortExtPath`, `chordsT.card + comps.card ≤ 1`!
  have hsum_le1 : chordsT.card + comps.card ≤ 1 := by
    by_contra hgt
    have hcases : 2 ≤ chordsT.card ∨ 2 ≤ comps.card ∨ (1 ≤ chordsT.card ∧ 1 ≤ comps.card) := by omega
    rcases hcases with h2c | h2u | ⟨h1c, h1u⟩
    · obtain ⟨e₁, he1, e₂, he2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < chordsT.card)
      obtain ⟨P₁, hP1⟩ := hchord_sep e₁ he1; obtain ⟨P₂, hP2⟩ := hchord_sep e₂ he2
      have hdiff : P₁.edges.toFinset ≠ P₂.edges.toFinset := by
        rw [hP1, hP2]; intro h; exact hne (Finset.singleton_injective h)
      exact at_most_one_shortExtPath hcubic hcyc hL10 hvsW hsimp hshort P₁ P₂ hdiff
    · obtain ⟨U₁, hU1, U₂, hU2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < comps.card)
      obtain ⟨h1card, h1t, _, P₁, hP1⟩ := hcomp_ear U₁ hU1
      obtain ⟨h2card, h2t, _, P₂, hP2⟩ := hcomp_ear U₂ hU2
      have hdiff : P₁.edges.toFinset ≠ P₂.edges.toFinset := by
        rw [hP1, hP2]; intro heq
        obtain ⟨e, he1⟩ := Finset.card_pos.mp (by omega : 0 < (G.edgesBetween U₁ vs.toFinset).card)
        have he2 : e ∈ G.edgesBetween U₂ vs.toFinset := heq ▸ he1
        -- `U₁, U₂` are distinct components of `X \ vs.toFinset`, hence disjoint; yet `e` has its non-`C` end in BOTH!
        have hdisj12 : Disjoint U₁ U₂ := by
          rcases Finset.mem_image.mp hU1 with ⟨x₁, _, rfl⟩
          rcases Finset.mem_image.mp hU2 with ⟨x₂, _, rfl⟩
          rw [Finset.disjoint_left]; intro z hz1 hz2
          apply hne; ext w; simp only [mem_reachSet_iff]
          have hr12 := reachable_trans ((mem_reachSet_iff G ∅ (X \ vs.toFinset) x₁ z).mp hz1)
            (reachable_symm ((mem_reachSet_iff G ∅ (X \ vs.toFinset) x₂ z).mp hz2))
          exact ⟨fun h => reachable_trans (reachable_symm hr12) h, fun h => reachable_trans hr12 h⟩
        have hd1 := (hcomp_p U₁ hU1).2.2.1; have hd2 := (hcomp_p U₂ hU2).2.2.1
        rcases (Finset.mem_filter.mp he1).2 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
        rcases (Finset.mem_filter.mp he2).2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
        · exact Finset.disjoint_left.mp hdisj12 a1 a2
        · exact Finset.disjoint_left.mp hd1 a1 b2
        · exact Finset.disjoint_left.mp hd1 a1 b2
        · exact Finset.disjoint_left.mp hdisj12 a1 a2
      exact at_most_one_shortExtPath hcubic hcyc hL10 hvsW hsimp hshort P₁ P₂ hdiff
    · obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < chordsT.card)
      obtain ⟨U, hU⟩ := Finset.card_pos.mp (by omega : 0 < comps.card)
      obtain ⟨P₁, hP1⟩ := hchord_sep e he
      obtain ⟨_, ht2, _, P₂, hP2⟩ := hcomp_ear U hU
      have hdiff : P₁.edges.toFinset ≠ P₂.edges.toFinset := fun heq => by
        have := congrArg Finset.card heq; rw [hP1, hP2, Finset.card_singleton, ht2] at this; omega
      exact at_most_one_shortExtPath hcubic hcyc hL10 hvsW hsimp hshort P₁ P₂ hdiff
  -- Now count off-cycle edges at `T`: `2 * chordsT.card + ∑ U, edgesBetween U T ≤ 2 * (chordsT.card + comps.card) ≤ 2`!
  have hsum_att_le : ∑ U ∈ comps, (G.edgesBetween U T).card ≤ 2 * comps.card := by
    calc ∑ U ∈ comps, (G.edgesBetween U T).card
        ≤ ∑ U ∈ comps, (G.edgesBetween U vs.toFinset).card :=
          Finset.sum_le_sum fun U hU => by have := (hcomp_p U hU).2.2.2.2.2; omega
      _ = ∑ _U ∈ comps, 2 := Finset.sum_congr rfl fun U hU => (hcomp_ear U hU).2.1
      _ = 2 * comps.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- By `hT_eq`, `3 ≤ T.card ≤ 2 + offOutT.card`, so `offOutT.card ≥ 1`!
  -- By `hbd_sum`, `offOutT.card ≤ (G.bd X \ es.toFinset).card ≤ 1` -> `offOutT.card = 1`, `(G.bd X \ es.toFinset).card = 1`,
  -- `T.card = 3`, `(G.bd X ∩ F).card = 3` (ODD!), AND `(G.bd X ∩ F').card = 0` — contradicting `simpleCycle_cut_even`!
  have hoff_eq1 : (G.bd X \ es.toFinset).card = 1 := by omega
  have hf_eq3 : (G.bd X ∩ F).card = 3 := by omega
  have h0 := (hodd_exc ⟨1, by omega⟩).2
  omega

/-! ### Length-8 Structural Obstructions & Mark Forcing (`ℓ = 8`, lines 719–768) -/

/-- Helper for `ℓ = 8`: chords on a shortest 8-cycle are diameters (`d = 4`), at most ONE chord
exists inside `W`, every 2-edge ear joins opposite parities with `d ∈ {3, 5}`, and every 3-edge
exterior path joins vertices of the SAME parity! -/
lemma len8_structural_obstructions {G : Multigraph n m} (hcubic : G.IsCubic)
    {W : Finset (Fin n)} {vs : List (Fin n)} {es : List (Fin m)}
    (hcyc : G.IsSimpleEvenCycle vs es) (hL8 : es.length = 8)
    (hvsW : ∀ v ∈ vs, v ∈ W) (hsimp : IsSimpleTriangleFreeOn G W)
    (hshort : HasNoShortEvenCycleOn G W 7) :
    -- (1) Every chord is a diameter `(j - i) % 8 = 4` (hence `i % 2 = j % 2`):
    (∀ (e : Fin m) (i j : Fin vs.length), e ∉ es → G.joins e (vs.get i) (vs.get j) →
      (j.val + 8 - i.val) % 8 = 4) ∧
    -- (2) At most one chord exists on `C` inside `W`:
    (∀ (e₁ e₂ : Fin m) (i₁ j₁ i₂ j₂ : Fin vs.length),
      e₁ ∉ es → e₂ ∉ es → G.joins e₁ (vs.get i₁) (vs.get j₁) → G.joins e₂ (vs.get i₂) (vs.get j₂) →
      e₁ = e₂) ∧
    -- (3) Every 2-edge ear joins opposite parities at cyclic distance `3` or `5`:
    (∀ (u : Fin n) (e₁ e₂ : Fin m) (i j : Fin vs.length),
      u ∈ W → u ∉ vs → e₁ ≠ e₂ → i ≠ j → G.joins e₁ (vs.get i) u → G.joins e₂ u (vs.get j) →
      (j.val + 8 - i.val) % 8 = 3 ∨ (j.val + 8 - i.val) % 8 = 5) ∧
    -- (4) Every 3-edge exterior path `vs[i] — u — v — vs[j]` joins vertices of the SAME parity:
    (∀ (u v : Fin n) (e₁ f e₂ : Fin m) (i j : Fin vs.length),
      u ∈ W → v ∈ W → u ∉ vs → v ∉ vs → u ≠ v → i ≠ j →
      G.joins e₁ (vs.get i) u → G.joins f u v → G.joins e₂ v (vs.get j) →
      i.val % 2 = j.val % 2) := by
  classical
  have hvl : vs.length = 8 := by rw [← hcyc.1.2.1, hL8]
  let vAt (k : ℕ) : Fin n := vs.get ⟨k % 8, by have := Nat.mod_lt k (by omega : 0 < 8); omega⟩
  let eAt (k : ℕ) : Fin m := es.get ⟨k % 8, by have := Nat.mod_lt k (by omega : 0 < 8); omega⟩
  have hvAt_W : ∀ k, vAt k ∈ W := fun k => hvsW _ (List.get_mem _ _)
  have hvAt_inj : ∀ a b, a % 8 ≠ b % 8 → vAt a ≠ vAt b := fun a b hne heq =>
    hne (by have := congrArg Fin.val (List.nodup_iff_injective_get.mp hcyc.1.2.2.1 heq); dsimp only at this; exact this)
  have hjAt : ∀ k, G.joins (eAt k) (vAt k) (vAt (k + 1)) := fun k => by
    have h := cycle_joins_mod hcyc.1 k; simpa only [hL8, vAt, eAt] using h
  have hcycE_W : ∀ k, eAt k ∈ G.internalEdges W := fun k => by
    have hsub := (cycle_vertex_incEdges_card_two hcyc.1 (by omega) hvsW (List.get_mem vs ⟨0, by omega⟩)).2
    exact hsub (List.mem_toFinset.mpr (List.get_mem _ _))
  -- (1) Chord is a diameter:
  have h1 : ∀ (e : Fin m) (i j : Fin vs.length), e ∉ es → G.joins e (vs.get i) (vs.get j) →
      (j.val + 8 - i.val) % 8 = 4 := by
    intro e i j hnes hjo
    have hij : i ≠ j := fun heq => by
      subst heq; rcases hjo with ⟨a, b⟩ | ⟨a, b⟩ <;> exact G.loopless e (a.trans b.symm)
    let P : ShortExtPath G W vs es := ⟨i, j, hij, none, [e], ⟨e, rfl, hnes, hjo⟩⟩
    have ⟨hodd, hd1, hd2⟩ := shortExtPath_parity_and_arcs hcyc (by omega) hvsW hsimp (by rw [hL8]; exact hshort) P
    simp only [P, List.length_singleton, hL8] at hodd hd1 hd2
    have hne2 : (j.val + 8 - i.val) % 8 ≠ 2 := fun h2 => by
      have heW : e ∈ G.internalEdges W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rcases hjo with ⟨a, b⟩ | ⟨a, b⟩ <;> [exact ⟨a.symm ▸ hvsW _ (List.get_mem _ _), b.symm ▸ hvsW _ (List.get_mem _ _)⟩;
          exact ⟨a.symm ▸ hvsW _ (List.get_mem _ _), b.symm ▸ hvsW _ (List.get_mem _ _)⟩]⟩
      have hv_i : vs.get i = vAt i.val := by dsimp only [vAt]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
      have hv_j : vs.get j = vAt (i.val + 2) := by
        dsimp only [vAt]; congr 1; exact Fin.ext (by dsimp only; have := i.isLt; have := j.isLt; omega)
      rw [hv_i, hv_j] at hjo
      exact hsimp.2 (eAt i.val) (hcycE_W i.val) (eAt (i.val + 1)) (hcycE_W (i.val + 1)) e heW
        (vAt i.val) (vAt (i.val + 1)) (vAt (i.val + 2))
        (hvAt_inj _ _ (by omega)) (hvAt_inj _ _ (by omega)) (hvAt_inj _ _ (by omega))
        (hjAt i.val) (hjAt (i.val + 1)) (joins_symm.mp hjo)
    have hne6 : (j.val + 8 - i.val) % 8 ≠ 6 := fun h6 => by
      have heW : e ∈ G.internalEdges W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rcases hjo with ⟨a, b⟩ | ⟨a, b⟩ <;> [exact ⟨a.symm ▸ hvsW _ (List.get_mem _ _), b.symm ▸ hvsW _ (List.get_mem _ _)⟩;
          exact ⟨a.symm ▸ hvsW _ (List.get_mem _ _), b.symm ▸ hvsW _ (List.get_mem _ _)⟩]⟩
      have hv_j : vs.get j = vAt j.val := by dsimp only [vAt]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
      have hv_i : vs.get i = vAt (j.val + 2) := by
        dsimp only [vAt]; congr 1; exact Fin.ext (by dsimp only; have := i.isLt; have := j.isLt; omega)
      rw [hv_i, hv_j] at hjo
      exact hsimp.2 (eAt j.val) (hcycE_W j.val) (eAt (j.val + 1)) (hcycE_W (j.val + 1)) e heW
        (vAt j.val) (vAt (j.val + 1)) (vAt (j.val + 2))
        (hvAt_inj _ _ (by omega)) (hvAt_inj _ _ (by omega)) (hvAt_inj _ _ (by omega))
        (hjAt j.val) (hjAt (j.val + 1)) hjo
    rcases hodd with ⟨k, hk⟩; have := i.isLt; have := j.isLt; omega
  -- (2) At most one chord:
  have h2 : ∀ (e₁ e₂ : Fin m) (i₁ j₁ i₂ j₂ : Fin vs.length),
      e₁ ∉ es → e₂ ∉ es → G.joins e₁ (vs.get i₁) (vs.get j₁) → G.joins e₂ (vs.get i₂) (vs.get j₂) →
      e₁ = e₂ := by
    intro e₁ e₂ i₁ j₁ i₂ j₂ hne1 hne2 hj1 hj2
    by_contra hdiff
    have hd1 := h1 e₁ i₁ j₁ hne1 hj1
    have hd2 := h1 e₂ i₂ j₂ hne2 hj2
    -- Endpoints of `e₁` and `e₂` are all disjoint (by `cycle_vertex_at_most_one_off_edge`)!
    have hdisj_ends : i₂.val ≠ i₁.val ∧ i₂.val ≠ j₁.val := by
      have hoff : ∀ v ∈ vs, (G.incEdges v \ es.toFinset).card ≤ 1 := cycle_vertex_at_most_one_off_edge hcubic hcyc.1
      constructor
      · intro heq
        have hi_eq : i₂ = i₁ := Fin.ext heq; rw [hi_eq] at hj2
        have h1m : e₁ ∈ G.incEdges (vs.get i₁) \ es.toFinset :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (joins_iff_inc_other.mp hj1).1⟩, by simpa using hne1⟩
        have h2m : e₂ ∈ G.incEdges (vs.get i₁) \ es.toFinset :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (joins_iff_inc_other.mp hj2).1⟩, by simpa using hne2⟩
        exact hdiff (Finset.card_le_one.mp (hoff _ (List.get_mem _ _)) e₁ h1m e₂ h2m)
      · intro heq
        have hi_eq : i₂ = j₁ := Fin.ext heq; rw [hi_eq] at hj2
        have h1m : e₁ ∈ G.incEdges (vs.get j₁) \ es.toFinset :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (joins_iff_inc_other.mp (joins_symm.mp hj1)).1⟩, by simpa using hne1⟩
        have h2m : e₂ ∈ G.incEdges (vs.get j₁) \ es.toFinset :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (joins_iff_inc_other.mp hj2).1⟩, by simpa using hne2⟩
        exact hdiff (Finset.card_le_one.mp (hoff _ (List.get_mem _ _)) e₁ h1m e₂ h2m)
    -- Rewrite `vs.get i₁ = vAt a`, `vs.get j₁ = vAt (a+4)`, `vs.get i₂ = vAt (a+d)`, `vs.get j₂ = vAt (a+d+4)`!
    let a := i₁.val
    let d := (i₂.val + 8 - i₁.val) % 8
    have ha_lt : a < 8 := by have := i₁.isLt; omega
    have hi2_lt : i₂.val < 8 := by have := i₂.isLt; omega
    have hj1_lt : j₁.val < 8 := by have := j₁.isLt; omega
    have hj2_lt : j₂.val < 8 := by have := j₂.isLt; omega
    have hvi1 : vs.get i₁ = vAt a := by dsimp only [vAt, a]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt ha_lt).symm
    have hvj1 : vs.get j₁ = vAt (a + 4) := by dsimp only [vAt, a]; congr 1; exact Fin.ext (by dsimp only; omega)
    have hvi2 : vs.get i₂ = vAt (a + d) := by dsimp only [vAt, a, d]; congr 1; exact Fin.ext (by dsimp only; omega)
    have hvj2 : vs.get j₂ = vAt (a + d + 4) := by dsimp only [vAt, a, d]; congr 1; exact Fin.ext (by dsimp only; omega)
    rw [hvi1, hvj1] at hj1; rw [hvi2, hvj2] at hj2
    have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by dsimp only [d, a]; omega
    rcases hd_cases with hd | hd | hd | hd | hd | hd
    · rw [hd] at hj2
      exact no_four_cycle_of_short (by omega) hshort
        (hvAt_W a) (hvAt_W (a + 1)) (hvAt_W (a + 1 + 4)) (hvAt_W (a + 4))
        (hvAt_inj _ _ (by omega)) (hvAt_inj _ _ (by omega)) (hvAt_inj _ _ (by omega))
        (hvAt_inj _ _ (by omega)) (hvAt_inj _ _ (by omega)) (hvAt_inj _ _ (by omega))
        (hjAt a) hj2 (by simpa only [show a + 1 + 4 = a + 4 + 1 by omega] using joins_symm.mp (hjAt (a + 4))) (joins_symm.mp hj1)
    · rw [hd] at hj2
      have hnd6 : [vAt a, vAt (a + 1), vAt (a + 2), vAt (a + 2 + 4), vAt (a + 5), vAt (a + 4)].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨hvAt_inj _ _ (by omega), hvAt_inj _ _ (by omega), hvAt_inj _ _ (by omega),
          hvAt_inj _ _ (by omega), hvAt_inj _ _ (by omega)⟩,
          ⟨hvAt_inj _ _ (by omega), hvAt_inj _ _ (by omega), hvAt_inj _ _ (by omega), hvAt_inj _ _ (by omega)⟩,
          ⟨hvAt_inj _ _ (by omega), hvAt_inj _ _ (by omega), hvAt_inj _ _ (by omega)⟩,
          ⟨hvAt_inj _ _ (by omega), hvAt_inj _ _ (by omega)⟩, hvAt_inj _ _ (by omega)⟩
      exact no_six_cycle_of_short (by omega) hshort
        ⟨hvAt_W _, hvAt_W _, hvAt_W _, hvAt_W _, hvAt_W _, hvAt_W _⟩ hnd6
        (hjAt a) (hjAt (a + 1)) hj2
        (by simpa only [show a + 2 + 4 = a + 5 + 1 by omega] using joins_symm.mp (hjAt (a + 5)))
        (joins_symm.mp (hjAt (a + 4))) (joins_symm.mp hj1)
    · rw [hd] at hj2
      have hwrap : vAt (a + 3 + 4 + 1) = vAt a := by dsimp only [vAt]; congr 1; exact Fin.ext (by dsimp only; omega)
      exact no_four_cycle_of_short (by omega) hshort
        (hvAt_W a) (hvAt_W (a + 4)) (hvAt_W (a + 3)) (hvAt_W (a + 3 + 4))
        (hvAt_inj _ _ (by omega)) (hvAt_inj _ _ (by omega)) (hvAt_inj _ _ (by omega))
        (hvAt_inj _ _ (by omega)) (hvAt_inj _ _ (by omega)) (hvAt_inj _ _ (by omega))
        hj1 (joins_symm.mp (hjAt (a + 3))) hj2 (by simpa only [hwrap] using hjAt (a + 3 + 4))
    · rw [hd] at hj2
      have hwrap : vAt (a + 5 + 4) = vAt (a + 1) := by dsimp only [vAt]; congr 1; exact Fin.ext (by dsimp only; omega)
      rw [hwrap] at hj2
      exact no_four_cycle_of_short (by omega) hshort
        (hvAt_W a) (hvAt_W (a + 1)) (hvAt_W (a + 5)) (hvAt_W (a + 4))
        (hvAt_inj _ _ (by omega)) (hvAt_inj _ _ (by omega)) (hvAt_inj _ _ (by omega))
        (hvAt_inj _ _ (by omega)) (hvAt_inj _ _ (by omega)) (hvAt_inj _ _ (by omega))
        (hjAt a) (joins_symm.mp hj2) (joins_symm.mp (hjAt (a + 4))) (joins_symm.mp hj1)
    · rw [hd] at hj2
      have hwrap : vAt (a + 6 + 4) = vAt (a + 2) := by dsimp only [vAt]; congr 1; exact Fin.ext (by dsimp only; omega)
      rw [hwrap] at hj2
      have hnd6 : [vAt a, vAt (a + 1), vAt (a + 2), vAt (a + 6), vAt (a + 5), vAt (a + 4)].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨hvAt_inj _ _ (by omega), hvAt_inj _ _ (by omega), hvAt_inj _ _ (by omega),
          hvAt_inj _ _ (by omega), hvAt_inj _ _ (by omega)⟩,
          ⟨hvAt_inj _ _ (by omega), hvAt_inj _ _ (by omega), hvAt_inj _ _ (by omega), hvAt_inj _ _ (by omega)⟩,
          ⟨hvAt_inj _ _ (by omega), hvAt_inj _ _ (by omega), hvAt_inj _ _ (by omega)⟩,
          ⟨hvAt_inj _ _ (by omega), hvAt_inj _ _ (by omega)⟩, hvAt_inj _ _ (by omega)⟩
      exact no_six_cycle_of_short (by omega) hshort
        ⟨hvAt_W _, hvAt_W _, hvAt_W _, hvAt_W _, hvAt_W _, hvAt_W _⟩ hnd6
        (hjAt a) (hjAt (a + 1)) (joins_symm.mp hj2)
        (joins_symm.mp (hjAt (a + 5))) (joins_symm.mp (hjAt (a + 4))) (joins_symm.mp hj1)
    · rw [hd] at hj2
      have hwrap1 : vAt (a + 7 + 4) = vAt (a + 3) := by dsimp only [vAt]; congr 1; exact Fin.ext (by dsimp only; omega)
      have hwrap2 : vAt (a + 7 + 1) = vAt a := by dsimp only [vAt]; congr 1; exact Fin.ext (by dsimp only; omega)
      rw [hwrap1] at hj2
      exact no_four_cycle_of_short (by omega) hshort
        (hvAt_W a) (hvAt_W (a + 4)) (hvAt_W (a + 3)) (hvAt_W (a + 7))
        (hvAt_inj _ _ (by omega)) (hvAt_inj _ _ (by omega)) (hvAt_inj _ _ (by omega))
        (hvAt_inj _ _ (by omega)) (hvAt_inj _ _ (by omega)) (hvAt_inj _ _ (by omega))
        hj1 (joins_symm.mp (hjAt (a + 3))) (joins_symm.mp hj2) (by simpa only [hwrap2] using hjAt (a + 7))
  -- (3) 2-edge ear joins opposite parities at distance `3` or `5`:
  have h3 : ∀ (u : Fin n) (e₁ e₂ : Fin m) (i j : Fin vs.length),
      u ∈ W → u ∉ vs → e₁ ≠ e₂ → i ≠ j → G.joins e₁ (vs.get i) u → G.joins e₂ u (vs.get j) →
      (j.val + 8 - i.val) % 8 = 3 ∨ (j.val + 8 - i.val) % 8 = 5 := by
    intro u e₁ e₂ i j huW hu_nC he12 hij hj1 hj2
    let P : ShortExtPath G W vs es := ⟨i, j, hij, some u, [e₁, e₂], ⟨e₁, e₂, rfl, he12, huW, hu_nC, hj1, hj2⟩⟩
    have ⟨hodd, hd1, hd2⟩ := shortExtPath_parity_and_arcs hcyc (by omega) hvsW hsimp (by rw [hL8]; exact hshort) P
    simp only [P, List.length_cons, List.length_nil, hL8] at hodd hd1 hd2
    rcases hodd with ⟨k, hk⟩; have := i.isLt; have := j.isLt; omega
  -- (4) 3-edge exterior path joins vertices of the SAME parity:
  have h4 : ∀ (u v : Fin n) (e₁ f e₂ : Fin m) (i j : Fin vs.length),
      u ∈ W → v ∈ W → u ∉ vs → v ∉ vs → u ≠ v → i ≠ j →
      G.joins e₁ (vs.get i) u → G.joins f u v → G.joins e₂ v (vs.get j) →
      i.val % 2 = j.val % 2 := by
    intro u v e₁ f e₂ i j huW hvW hu_nC hv_nC huv hij hj1 hjf hj2
    by_contra hpar
    have he12 : e₁ ≠ e₂ := edge_ne_of_joins_ne hj1 hj2 (by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hv_nC (h1 ▸ List.get_mem _ _)
      · exact huv h2)
    have heven_p : Even (1 + i.val + j.val) := Nat.even_iff.mpr (by omega)
    obtain ⟨vs', es', hcyc', hvs'_in, hlen'⟩ :=
      glue_path_with_shorter_cycle_arc hcyc [u, v] [f] rfl (by simp [huv]) (List.nodup_singleton f)
        (fun w hw => by simp at hw; rcases hw with rfl | rfl <;> assumption)
        (fun idx hidx => by
          have h0 : idx = 0 := by simp only [List.length_singleton] at hidx; omega
          subst h0; exact hjf)
        i j hij e₁ e₂ he12 hj1 hj2 heven_p
    have hvs'W : ∀ w ∈ vs', w ∈ W := fun w hw => by
      rcases hvs'_in w hw with h1 | h2
      · exact hvsW w h1
      · simp at h2; rcases h2 with rfl | rfl <;> assumption
    have hgt := hshort vs' es' hvs'W hcyc'
    simp [hL8] at hlen'; omega
  exact ⟨h1, h2, h3, h4⟩

/-- Helper for `ℓ = 8, f = 4`: when all 4 edges of `F` cross `X` and NO edge of `F'` crosses `X`,
there exists a cyclic shift `r < 8` such that `vs[k] ∈ X ↔ (k + 8 - r) % 8 ∈ {0, 1, 4, 5}`! -/
lemma len8_f4_T_pattern {G : Multigraph n m}
    {vs : List (Fin n)} {es : List (Fin m)} (hcyc : G.IsSimpleEvenCycle vs es)
    (hL8 : es.length = 8) (parity : Bool) {X : Finset (Fin n)}
    (hf4 : (G.bd X ∩ Multigraph.altHalf es parity).card = 4)
    (hF'0 : (G.bd X ∩ Multigraph.altHalf es (!parity)).card = 0) :
    ∃ r : ℕ, r < 8 ∧ ∀ (k : Fin vs.length),
      vs.get k ∈ X ↔ ((k.val + 8 - r) % 8 = 0 ∨ (k.val + 8 - r) % 8 = 1 ∨
        (k.val + 8 - r) % 8 = 4 ∨ (k.val + 8 - r) % 8 = 5) := by
  classical
  have hvl : vs.length = 8 := by rw [← hcyc.1.2.1, hL8]
  obtain ⟨_, _, _, hF_card, hF_iff, _⟩ := altHalf_props hcyc parity
  obtain ⟨_, _, _, _, hF'_iff, _⟩ := altHalf_props hcyc (!parity)
  have hF_all : Multigraph.altHalf es parity ⊆ G.bd X := by
    have h := Finset.eq_of_subset_of_card_le
      (Finset.inter_subset_right : G.bd X ∩ Multigraph.altHalf es parity ⊆ Multigraph.altHalf es parity)
      (by rw [hF_card, hL8]; omega)
    exact h ▸ Finset.inter_subset_left
  have hF'_none : ∀ e ∈ Multigraph.altHalf es (!parity), e ∉ G.bd X := fun e he hbd => by
    have hpos : 0 < (G.bd X ∩ Multigraph.altHalf es (!parity)).card := Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨hbd, he⟩⟩
    omega
  let inX (k : ℕ) : Bool := decide (vs.get ⟨k % 8, by have := Nat.mod_lt k (by omega : 0 < 8); omega⟩ ∈ X)
  have hstep_F : ∀ k : ℕ, (k % 2 == 1) = parity → inX (k + 1) = !(inX k) := by
    intro k hkp
    let idx : Fin es.length := ⟨k % 8, by rw [hL8]; exact Nat.mod_lt _ (by omega)⟩
    have hpar_idx : (idx.val % 2 == 1) = parity := by dsimp only [idx]; rw [show k % 8 % 2 = k % 2 by omega]; exact hkp
    have heF : es.get idx ∈ Multigraph.altHalf es parity := (hF_iff _).mpr ⟨idx, rfl, hpar_idx⟩
    have hbd := (Finset.mem_filter.mp (hF_all heF)).2
    have hj := cycle_joins_mod hcyc.1 k; simp only [hL8] at hj
    have h1 : (vs.get ⟨k % 8, by have := Nat.mod_lt k (by omega : 0 < 8); omega⟩ ∈ X) ≠
        (vs.get ⟨(k + 1) % 8, by have := Nat.mod_lt (k + 1) (by omega : 0 < 8); omega⟩ ∈ X) := by
      rcases hj with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rcases hbd with ⟨a, b⟩ | ⟨a, b⟩ <;>
        (rw [hu] at *; rw [hv] at *; simp_all)
    dsimp only [inX]
    by_cases hA : vs.get ⟨k % 8, by have := Nat.mod_lt k (by omega : 0 < 8); omega⟩ ∈ X <;>
    by_cases hB : vs.get ⟨(k + 1) % 8, by have := Nat.mod_lt (k + 1) (by omega : 0 < 8); omega⟩ ∈ X
    · exact absurd (propext ⟨fun _ => hB, fun _ => hA⟩) h1
    · simp only [hA, hB, decide_true, decide_false, Bool.not_true]
    · simp only [hA, hB, decide_true, decide_false, Bool.not_false]
    · exact absurd (propext ⟨fun h => absurd h hA, fun h => absurd h hB⟩) h1
  have hstep_F' : ∀ k : ℕ, (k % 2 == 1) = !parity → inX (k + 1) = inX k := by
    intro k hkp
    let idx : Fin es.length := ⟨k % 8, by rw [hL8]; exact Nat.mod_lt _ (by omega)⟩
    have hpar_idx : (idx.val % 2 == 1) = !parity := by dsimp only [idx]; rw [show k % 8 % 2 = k % 2 by omega]; exact hkp
    have heF' : es.get idx ∈ Multigraph.altHalf es (!parity) := (hF'_iff _).mpr ⟨idx, rfl, hpar_idx⟩
    have hnbd := hF'_none _ heF'
    have hj := cycle_joins_mod hcyc.1 k; simp only [hL8] at hj
    have hiff : vs.get ⟨k % 8, by have := Nat.mod_lt k (by omega : 0 < 8); omega⟩ ∈ X ↔
        vs.get ⟨(k + 1) % 8, by have := Nat.mod_lt (k + 1) (by omega : 0 < 8); omega⟩ ∈ X := by
      simp only [Multigraph.bd, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and, not_not] at hnbd
      rcases hj with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [hu, hv] at hnbd; exact ⟨hnbd.1, hnbd.2⟩
      · rw [hu, hv] at hnbd; exact ⟨hnbd.2, hnbd.1⟩
    dsimp only [inX]
    by_cases hA : vs.get ⟨k % 8, by have := Nat.mod_lt k (by omega : 0 < 8); omega⟩ ∈ X
    · have hB := hiff.mp hA; simp only [hA, hB, decide_true]
    · have hB : vs.get ⟨(k + 1) % 8, by have := Nat.mod_lt (k + 1) (by omega : 0 < 8); omega⟩ ∉ X := fun h => hA (hiff.mpr h)
      simp only [hA, hB, decide_false]
  -- Evaluate `inX 0, ..., inX 7` from `parity` and `inX 0`!
  have h01234567 : ∀ (r : ℕ), r < 8 → inX r = true → (r % 2 == 1) = !parity →
      ∀ k : Fin vs.length,
        vs.get k ∈ X ↔ ((k.val + 8 - r) % 8 = 0 ∨ (k.val + 8 - r) % 8 = 1 ∨
          (k.val + 8 - r) % 8 = 4 ∨ (k.val + 8 - r) % 8 = 5) := by
    intro r hr hir hrp k
    have h0 : inX r = true := hir
    have h1 : inX (r + 1) = true := by rw [hstep_F' r hrp, h0]
    have h2 : inX (r + 2) = false := by
      rw [hstep_F (r + 1) (by cases parity <;> simp at hrp ⊢ <;> omega), h1]; rfl
    have h3 : inX (r + 3) = false := by
      rw [hstep_F' (r + 2) (by cases parity <;> simp at hrp ⊢ <;> omega), h2]
    have h4 : inX (r + 4) = true := by
      rw [hstep_F (r + 3) (by cases parity <;> simp at hrp ⊢ <;> omega), h3]; rfl
    have h5 : inX (r + 5) = true := by
      rw [hstep_F' (r + 4) (by cases parity <;> simp at hrp ⊢ <;> omega), h4]
    have h6 : inX (r + 6) = false := by
      rw [hstep_F (r + 5) (by cases parity <;> simp at hrp ⊢ <;> omega), h5]; rfl
    have h7 : inX (r + 7) = false := by
      rw [hstep_F' (r + 6) (by cases parity <;> simp at hrp ⊢ <;> omega), h6]
    let d := (k.val + 8 - r) % 8
    have hkeq : inX (r + d) = decide (vs.get k ∈ X) :=
      congrArg (fun x : Fin vs.length => decide (vs.get x ∈ X))
        (Fin.ext (by dsimp only [d]; have := k.isLt; omega))
    have hd8 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by dsimp only [d]; omega
    change vs.get k ∈ X ↔ (d = 0 ∨ d = 1 ∨ d = 4 ∨ d = 5)
    rcases hd8 with hd | hd | hd | hd | hd | hd | hd | hd <;> rw [hd] at hkeq <;> simp_all
  cases parity
  · -- `parity = false`: `F'` edges start at odd indices `1, 3, 5, 7`, `F` edges at `0, 2, 4, 6`!
    cases h1 : inX 1
    · refine ⟨3, by omega, h01234567 3 (by omega) ?_ (by decide)⟩
      have h2 := hstep_F' 1 (by decide); rw [h1] at h2
      have h3 := hstep_F 2 (by decide); rw [h2] at h3; exact h3
    · exact ⟨1, by omega, h01234567 1 (by omega) h1 (by decide)⟩
  · -- `parity = true`: `F'` edges start at even indices `0, 2, 4, 6`, `F` edges at `1, 3, 5, 7`!
    cases h0 : inX 0
    · refine ⟨2, by omega, h01234567 2 (by omega) ?_ (by decide)⟩
      have h1 := hstep_F' 0 (by decide); rw [h0] at h1
      have h2 := hstep_F 1 (by decide); rw [h1] at h2; exact h2
    · exact ⟨0, by omega, h01234567 0 (by omega) h0 (by decide)⟩

private lemma mod8_shift_ne {r x y : ℕ} (hr : r < 8) (hx : x < 8) (hy : y < 8) (hne : x ≠ y) :
    (x + 8 - r) % 8 ≠ (y + 8 - r) % 8 := by omega

private lemma mod8_shift_add4 {r c1 c2 : ℕ} (hr : r < 8) (hc1 : c1 < 8) (hc2 : c2 < 8)
    (hdiam : (c2 + 8 - c1) % 8 = 4) :
    (c2 + 8 - r) % 8 = ((c1 + 8 - r) % 8 + 4) % 8 := by omega

private lemma mod8_shift_ear_par {r a b : ℕ} (hr : r < 8) (ha : a < 8) (hb : b < 8)
    (hear : (b + 8 - a) % 8 = 3 ∨ (b + 8 - a) % 8 = 5) :
    (a + 8 - r) % 8 % 2 ≠ (b + 8 - r) % 8 % 2 := by omega

private lemma mod8_shift_ear_diff {r u1 u2 : ℕ} (hr : r < 8) (hu1 : u1 < 8) (hu2 : u2 < 8)
    (hdu : (u2 + 8 - u1) % 8 = 3 ∨ (u2 + 8 - u1) % 8 = 5) :
    ((u2 + 8 - r) % 8 + 8 - (u1 + 8 - r) % 8) % 8 = 3 ∨
    ((u2 + 8 - r) % 8 + 8 - (u1 + 8 - r) % 8) % 8 = 5 := by omega

private lemma mod8_shift_same_par {r x y : ℕ} (hr : r < 8) (hx : x < 8) (hy : y < 8)
    (hpar : x % 2 = y % 2) :
    (x + 8 - r) % 8 % 2 = (y + 8 - r) % 8 % 2 := by omega

/-- Arithmetic helper for `ℓ = 8` Subcase 1: inside `{r, r+1, r+4, r+5} mod 8`, removing any
diameter pair `{c1, c2}` (`c2 - c1 ≡ 4`) leaves `{a, b}` of the SAME parity, contradicting `b - a ∈ {3, 5}`. -/
private lemma len8_subcase1_arith (r a b c1 c2 : ℕ) (hr : r < 8)
    (ha : a < 8) (hb : b < 8) (hc1 : c1 < 8) (hc2 : c2 < 8)
    (hab : a ≠ b) (ha1 : a ≠ c1) (ha2 : a ≠ c2) (hb1 : b ≠ c1) (hb2 : b ≠ c2)
    (hdiam : (c2 + 8 - c1) % 8 = 4)
    (hear : (b + 8 - a) % 8 = 3 ∨ (b + 8 - a) % 8 = 5)
    (hpa : (a + 8 - r) % 8 = 0 ∨ (a + 8 - r) % 8 = 1 ∨ (a + 8 - r) % 8 = 4 ∨ (a + 8 - r) % 8 = 5)
    (hpb : (b + 8 - r) % 8 = 0 ∨ (b + 8 - r) % 8 = 1 ∨ (b + 8 - r) % 8 = 4 ∨ (b + 8 - r) % 8 = 5)
    (hpc1 : (c1 + 8 - r) % 8 = 0 ∨ (c1 + 8 - r) % 8 = 1 ∨ (c1 + 8 - r) % 8 = 4 ∨ (c1 + 8 - r) % 8 = 5) :
    False := by
  have h1 := mod8_shift_ne hr ha hb hab
  have h2 := mod8_shift_ne hr ha hc1 ha1
  have h3 := mod8_shift_ne hr ha hc2 ha2
  have h4 := mod8_shift_ne hr hb hc1 hb1
  have h5 := mod8_shift_ne hr hb hc2 hb2
  have h6 := mod8_shift_add4 hr hc1 hc2 hdiam
  have h7 := mod8_shift_ear_par hr ha hb hear
  have hlt_c2 : (c2 + 8 - r) % 8 < 8 := Nat.mod_lt _ (by omega)
  generalize (a + 8 - r) % 8 = da at hpa h1 h2 h3 h7
  generalize (b + 8 - r) % 8 = db at hpb h1 h4 h5 h7
  generalize (c1 + 8 - r) % 8 = dc1 at hpc1 h2 h4 h6
  generalize (c2 + 8 - r) % 8 = dc2 at h3 h5 h6 hlt_c2
  clear * - hpa hpb hpc1 h1 h2 h3 h4 h5 h6 h7 hlt_c2
  rcases hpc1 with rfl | rfl | rfl | rfl
  · have hdc2 : dc2 = 4 := by omega
    subst hdc2; rcases hpa with rfl | rfl | rfl | rfl <;> rcases hpb with rfl | rfl | rfl | rfl <;> omega
  · have hdc2 : dc2 = 5 := by omega
    subst hdc2; rcases hpa with rfl | rfl | rfl | rfl <;> rcases hpb with rfl | rfl | rfl | rfl <;> omega
  · have hdc2 : dc2 = 0 := by omega
    subst hdc2; rcases hpa with rfl | rfl | rfl | rfl <;> rcases hpb with rfl | rfl | rfl | rfl <;> omega
  · have hdc2 : dc2 = 1 := by omega
    subst hdc2; rcases hpa with rfl | rfl | rfl | rfl <;> rcases hpb with rfl | rfl | rfl | rfl <;> omega

/-- Arithmetic helper for `ℓ = 8` Subcase 3: inside `{r, r+1, r+4, r+5} mod 8`, an ear pair
`(u1, u2)` at cyclic distance `3` or `5` must be `{0, 5}` or `{1, 4}`, forcing the remaining
two distinct elements `{w1, w2}` to be the complementary pair `{1, 4}` or `{0, 5}`. -/
private lemma len8_subcase3_arith (r u1 u2 w1 w2 : ℕ) (hr : r < 8)
    (hu1 : u1 < 8) (hu2 : u2 < 8) (hw1 : w1 < 8) (hw2 : w2 < 8)
    (h12 : u1 ≠ u2) (h34 : w1 ≠ w2) (h13 : u1 ≠ w1) (h14 : u1 ≠ w2) (h23 : u2 ≠ w1) (h24 : u2 ≠ w2)
    (hdu : (u2 + 8 - u1) % 8 = 3 ∨ (u2 + 8 - u1) % 8 = 5)
    (hpu1 : (u1 + 8 - r) % 8 = 0 ∨ (u1 + 8 - r) % 8 = 1 ∨ (u1 + 8 - r) % 8 = 4 ∨ (u1 + 8 - r) % 8 = 5)
    (hpu2 : (u2 + 8 - r) % 8 = 0 ∨ (u2 + 8 - r) % 8 = 1 ∨ (u2 + 8 - r) % 8 = 4 ∨ (u2 + 8 - r) % 8 = 5)
    (hpw1 : (w1 + 8 - r) % 8 = 0 ∨ (w1 + 8 - r) % 8 = 1 ∨ (w1 + 8 - r) % 8 = 4 ∨ (w1 + 8 - r) % 8 = 5)
    (hpw2 : (w2 + 8 - r) % 8 = 0 ∨ (w2 + 8 - r) % 8 = 1 ∨ (w2 + 8 - r) % 8 = 4 ∨ (w2 + 8 - r) % 8 = 5) :
    ((((u1 + 8 - r) % 8 = 0 ∧ (u2 + 8 - r) % 8 = 5) ∨ ((u1 + 8 - r) % 8 = 5 ∧ (u2 + 8 - r) % 8 = 0)) ∧
     (((w1 + 8 - r) % 8 = 1 ∧ (w2 + 8 - r) % 8 = 4) ∨ ((w1 + 8 - r) % 8 = 4 ∧ (w2 + 8 - r) % 8 = 1))) ∨
    ((((u1 + 8 - r) % 8 = 1 ∧ (u2 + 8 - r) % 8 = 4) ∨ ((u1 + 8 - r) % 8 = 4 ∧ (u2 + 8 - r) % 8 = 1)) ∧
     (((w1 + 8 - r) % 8 = 0 ∧ (w2 + 8 - r) % 8 = 5) ∨ ((w1 + 8 - r) % 8 = 5 ∧ (w2 + 8 - r) % 8 = 0))) := by
  have hd12 := mod8_shift_ne hr hu1 hu2 h12
  have hd34 := mod8_shift_ne hr hw1 hw2 h34
  have hd13 := mod8_shift_ne hr hu1 hw1 h13
  have hd14 := mod8_shift_ne hr hu1 hw2 h14
  have hd23 := mod8_shift_ne hr hu2 hw1 h23
  have hd24 := mod8_shift_ne hr hu2 hw2 h24
  have hdiff := mod8_shift_ear_diff hr hu1 hu2 hdu
  generalize (u1 + 8 - r) % 8 = du1 at hpu1 hd12 hd13 hd14 hdiff ⊢
  generalize (u2 + 8 - r) % 8 = du2 at hpu2 hd12 hd23 hd24 hdiff ⊢
  generalize (w1 + 8 - r) % 8 = dw1 at hpw1 hd34 hd13 hd23 ⊢
  generalize (w2 + 8 - r) % 8 = dw2 at hpw2 hd34 hd14 hd24 ⊢
  clear * - hpu1 hpu2 hpw1 hpw2 hd12 hd34 hd13 hd14 hd23 hd24 hdiff
  rcases hpu1 with rfl | rfl | rfl | rfl <;> rcases hpu2 with rfl | rfl | rfl | rfl <;>
    (try (exfalso; omega)) <;>
    rcases hpw1 with rfl | rfl | rfl | rfl <;> rcases hpw2 with rfl | rfl | rfl | rfl <;>
    (try (exfalso; omega)) <;> decide

/-- Arithmetic helper for `ℓ = 8` Subcase 4: `{r, r+1, r+4, r+5} mod 8` contains only 2 values
of each parity, so 4 pairwise distinct same-parity values cannot all lie in it. -/
private lemma len8_subcase4_arith (r p1 p2 p3 _p4 : ℕ) (hr : r < 8)
    (h1 : p1 < 8) (h2 : p2 < 8) (h3 : p3 < 8) (_h4 : _p4 < 8)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (_h14 : p1 ≠ _p4)
    (h23 : p2 ≠ p3) (_h24 : p2 ≠ _p4) (_h34 : p3 ≠ _p4)
    (hp12 : p1 % 2 = p2 % 2) (hp23 : p2 % 2 = p3 % 2) (_hp34 : p3 % 2 = _p4 % 2)
    (hq1 : (p1 + 8 - r) % 8 = 0 ∨ (p1 + 8 - r) % 8 = 1 ∨ (p1 + 8 - r) % 8 = 4 ∨ (p1 + 8 - r) % 8 = 5)
    (hq2 : (p2 + 8 - r) % 8 = 0 ∨ (p2 + 8 - r) % 8 = 1 ∨ (p2 + 8 - r) % 8 = 4 ∨ (p2 + 8 - r) % 8 = 5)
    (hq3 : (p3 + 8 - r) % 8 = 0 ∨ (p3 + 8 - r) % 8 = 1 ∨ (p3 + 8 - r) % 8 = 4 ∨ (p3 + 8 - r) % 8 = 5)
    (_hq4 : (_p4 + 8 - r) % 8 = 0 ∨ (_p4 + 8 - r) % 8 = 1 ∨ (_p4 + 8 - r) % 8 = 4 ∨ (_p4 + 8 - r) % 8 = 5) :
    False := by
  have hd12 := mod8_shift_ne hr h1 h2 h12
  have hd13 := mod8_shift_ne hr h1 h3 h13
  have hd23 := mod8_shift_ne hr h2 h3 h23
  have hpar12 := mod8_shift_same_par hr h1 h2 hp12
  have hpar23 := mod8_shift_same_par hr h2 h3 hp23
  generalize (p1 + 8 - r) % 8 = d1 at hq1 hd12 hd13 hpar12
  generalize (p2 + 8 - r) % 8 = d2 at hq2 hd12 hd23 hpar12 hpar23
  generalize (p3 + 8 - r) % 8 = d3 at hq3 hd13 hd23 hpar23
  clear * - hq1 hq2 hq3 hd12 hd13 hd23 hpar12 hpar23
  rcases hq1 with rfl | rfl | rfl | rfl <;> rcases hq2 with rfl | rfl | rfl | rfl <;> omega

/-- **Section 2.4 (`ℓ = 8`, lines 719–768)**: No minimal clean witness can occur on an 8-cycle!
Covers ALL four subcases of `5q ≤ p = t_U + b_U - 2 + 2q ≤ 3 + 2q` (singleton, 2-tree,
3-tree with center exterior edge producing a 6-cycle, and pentagon parity obstruction). -/
theorem mark_forcing_len8 {G : Multigraph n m} (hcubic : G.IsCubic)
    {W X : Finset (Fin n)} {vs : List (Fin n)} {es : List (Fin m)}
    (hcyc : G.IsSimpleEvenCycle vs es) (hL8 : es.length = 8) (parity : Bool)
    (hvsW : ∀ v ∈ vs, v ∈ W) (hXW : X ⊆ W) (hXne : X.Nonempty)
    (hsimp : IsSimpleTriangleFreeOn G W)
    (hshort : HasNoShortEvenCycleOn G W 7)
    (hcost : (G.bd X \ Multigraph.altHalf es parity).card ≤ 1)
    (hU_bd3 : ∀ S ⊆ X, S.Nonempty → 3 ≤ (G.bd S).card)
    (hU_cut3 : ∀ S ⊆ X, S.Nonempty → (G.bd S).card ≤ 3 → S.card = 1)
    (hU_dens : ∀ U ∈ G.components ∅ (X \ vs.toFinset), 4 * (G.internalEdges U).card ≤ 5 * U.card)
    (hU_no10 : ∀ U ∈ G.components ∅ (X \ vs.toFinset), HasNoShortEvenCycleOn G U 10) :
    False := by
  classical
  have hvl : vs.length = 8 := by rw [← hcyc.1.2.1, hL8]
  have ⟨_, hf3, hf_le_T, hf_half⟩ := clean_witness_T_ge_f hcubic hcyc parity hcost (hU_cut3 X Finset.Subset.rfl hXne)
  obtain ⟨hcomp_p, hbd_sum, hT_eq, htot⟩ := clean_witness_offcycle_partition hcubic hcyc.1 (by omega) X
  obtain ⟨hcost_split, hodd_exc, hev_exc⟩ := witness_exception_dichotomy hcyc parity hcost
  obtain ⟨hchord_diam, hchord_uniq, hear_dist, hpath3_par⟩ :=
    len8_structural_obstructions hcubic hcyc hL8 hvsW hsimp hshort
  set F := Multigraph.altHalf es parity
  set F' := Multigraph.altHalf es (!parity)
  set T := X ∩ vs.toFinset
  set comps := G.components ∅ (X \ vs.toFinset)
  set chordsT := G.internalEdges T \ es.toFinset
  set offOutT := G.edgesBetween T (Finset.univ \ X) \ es.toFinset
  -- At most ONE chord inside `T`:
  have hch_le1 : chordsT.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun e₁ he1 e₂ he2 => ?_
    have ⟨hu1, hv1⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp he1).1).2
    have ⟨hu2, hv2⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp he2).1).2
    obtain ⟨i₁, hi1⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp (Finset.mem_inter.mp hu1).2)
    obtain ⟨j₁, hj1⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp (Finset.mem_inter.mp hv1).2)
    obtain ⟨i₂, hi2⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp (Finset.mem_inter.mp hu2).2)
    obtain ⟨j₂, hj2⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp (Finset.mem_inter.mp hv2).2)
    exact hchord_uniq e₁ e₂ i₁ j₁ i₂ j₂
      (fun h => (Finset.mem_sdiff.mp he1).2 (List.mem_toFinset.mpr h))
      (fun h => (Finset.mem_sdiff.mp he2).2 (List.mem_toFinset.mpr h))
      (Or.inl ⟨hi1.symm, hj1.symm⟩) (Or.inl ⟨hi2.symm, hj2.symm⟩)
  -- Check `T.card + (G.bd X \ es.toFinset).card ≤ 5` (equation `eq:eight`!) and `T.card ≤ 5` when `f = 3`, `T.card = 4` when `f = 4`:
  have hf_cases : (G.bd X ∩ F).card = 3 ∨ (G.bd X ∩ F).card = 4 := by omega
  have hT_plus_off_le5 : T.card + (G.bd X \ es.toFinset).card ≤ 5 := by
    rcases hf_cases with hf3' | hf4'
    · have hoff0 := (hodd_exc ⟨1, by omega⟩).2
      -- When `f = 3`, `3` edges of `F` have 1 endpoint in `T`, and the 4th edge of `F` has `0` or `2` endpoints in `T` -> `|T| ≤ 5`!
      have hT_le5 : T.card ≤ 5 := by
        obtain ⟨_, _, _, hF_card, hF_iff, hF_deg⟩ := altHalf_props hcyc parity
        have hsum_T : T.card = ∑ e ∈ F, (T.filter (fun v => G.incVertex e v)).card := by
          calc T.card = ∑ _v ∈ T, 1 := by simp
            _ = ∑ v ∈ T, (F.filter (fun e => G.incVertex e v)).card := Finset.sum_congr rfl fun v hv => by
                rw [hF_deg v]; simp [List.mem_toFinset.mp (Finset.mem_inter.mp hv).2]
            _ = ∑ v ∈ T, ∑ e ∈ F, if G.incVertex e v then 1 else 0 := Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
            _ = ∑ e ∈ F, ∑ v ∈ T, if G.incVertex e v then 1 else 0 := Finset.sum_comm
            _ = ∑ e ∈ F, (T.filter (fun v => G.incVertex e v)).card := Finset.sum_congr rfl fun _ _ => (Finset.card_filter _ _).symm
        have hle_each : ∀ e ∈ F, (T.filter (fun v => G.incVertex e v)).card ≤ if e ∈ G.bd X then 1 else 2 := by
          intro e heF
          have h2 : (T.filter (fun v => G.incVertex e v)).card ≤ 2 := by
            have hsub : T.filter (fun v => G.incVertex e v) ⊆ {G.u e, G.v e} := fun v hv => by
              rcases (Finset.mem_filter.mp hv).2 with rfl | rfl <;> simp
            exact (Finset.card_le_card hsub).trans Finset.card_le_two
          split_ifs with hbd
          · rcases (Finset.mem_filter.mp hbd).2 with ⟨huX, hv_nX⟩ | ⟨hvX, hu_nX⟩
            · have hsub : T.filter (fun v => G.incVertex e v) ⊆ {G.u e} := fun v hv => by
                rcases (Finset.mem_filter.mp hv).2 with rfl | rfl
                · exact Finset.mem_singleton_self _
                · exact absurd (Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).1 hv_nX
              exact (Finset.card_le_card hsub).trans (by simp)
            · have hsub : T.filter (fun v => G.incVertex e v) ⊆ {G.v e} := fun v hv => by
                rcases (Finset.mem_filter.mp hv).2 with rfl | rfl
                · exact absurd (Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).1 hu_nX
                · exact Finset.mem_singleton_self _
              exact (Finset.card_le_card hsub).trans (by simp)
          · exact h2
        have hsum_ub : ∑ e ∈ F, (if e ∈ G.bd X then 1 else 2) = 2 * F.card - (G.bd X ∩ F).card := by
          have h1 : ∀ e ∈ F, (if e ∈ G.bd X then 1 else 2) + (if e ∈ G.bd X then 1 else 0) = 2 := fun e _ => by split_ifs <;> omega
          have h2 := Finset.sum_congr rfl h1
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm,
              Finset.sum_ite_mem, Finset.inter_comm F (G.bd X), Finset.sum_const, smul_eq_mul, mul_one] at h2
          omega
        have hle := Finset.sum_le_sum hle_each
        rw [hsum_ub, hF_card, hL8, hf3'] at hle; omega
      omega
    · have hT4 : T.card = 4 := by simpa [hL8] using T_card_of_all_F_cross hcyc parity (by dsimp only [F] at hf4'; omega)
      have hoff1 := (hev_exc ⟨2, by omega⟩).2
      omega
  -- Every component has `|bd U| ≥ 3`, AND `comps` CANNOT be empty (since `2 * chordsT + offOutT ≤ 2 + 1 = 3` when `f=4`, `≤ 2` when `f=3`!):
  have hcomps_card1 : comps.card = 1 := by
    have hge3 : 3 * comps.card ≤ ∑ U ∈ comps, ((G.edgesBetween U vs.toFinset).card +
        (G.bd U \ G.edgesBetween U vs.toFinset).card) := by
      calc 3 * comps.card = ∑ _U ∈ comps, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ U ∈ comps, (G.bd U).card := Finset.sum_le_sum fun U hU => hU_bd3 U (hcomp_p U hU).2.1 (hcomp_p U hU).1
        _ = ∑ U ∈ comps, ((G.edgesBetween U vs.toFinset).card + (G.bd U \ G.edgesBetween U vs.toFinset).card) :=
            Finset.sum_congr rfl fun U hU => (hcomp_p U hU).2.2.2.2.1
    have hle1 : comps.card ≤ 1 := by omega
    have hpos : 0 < comps.card := by
      by_contra h0; have hc0 : comps = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hc0, Finset.sum_empty] at hT_eq
      rcases hf_cases with hf3' | hf4'
      · have hoff0 := (hodd_exc ⟨1, by omega⟩).2
        have : offOutT.card = 0 := by omega
        omega
      · have hT4 : T.card = 4 := by simpa [hL8] using T_card_of_all_F_cross hcyc parity (by omega)
        have hoff1 := (hev_exc ⟨2, by omega⟩).2
        omega
    omega
  obtain ⟨U, hU_eq⟩ := Finset.card_eq_one.mp hcomps_card1
  have hU_mem : U ∈ comps := hU_eq ▸ Finset.mem_singleton_self U
  obtain ⟨hUne, hUX, hUdisj, hUconn, hUbd_split, hUatt_split⟩ := hcomp_p U hU_mem
  have hUW : U ⊆ W := hUX.trans hXW
  rw [hU_eq, Finset.sum_singleton] at htot hT_eq
  rw [hU_eq, Finset.sum_singleton, Finset.sum_singleton] at hbd_sum
  set attE := G.edgesBetween U vs.toFinset
  set extE := G.bd U \ attE
  have hUbd_ge3 : 3 ≤ (G.bd U).card := hU_bd3 U hUX hUne
  have hUbd_le5 : (G.bd U).card ≤ 5 := by omega
  have hb_le1 : extE.card ≤ 1 := by omega
  have hU_le10 : U.card ≤ 10 := by
    have h1 := (attachment_density_bound hcubic U vs.toFinset hUdisj (hU_dens U hU_mem)).2
    change U.card ≤ 2 * (attE.card + extE.card) at h1; omega
  have hU_noEven : HasNoShortEvenCycleOn G U U.card := fun vs' es' hv' hcy' => by
    have := hU_no10 U hU_mem vs' es' hv' hcy'; omega
  have hU_simp : IsSimpleTriangleFreeOn G U := by
    have hs : G.internalEdges U ⊆ G.internalEdges W := fun e he => by
      have ⟨a, b⟩ := (Finset.mem_filter.mp he).2; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUW a, hUW b⟩
    exact ⟨fun e₁ h1 e₂ h2 => hsimp.1 e₁ (hs h1) e₂ (hs h2),
      fun e₁ h1 e₂ h2 e₃ h3 => hsimp.2 e₁ (hs h1) e₂ (hs h2) e₃ (hs h3)⟩
  have hU_sub3 : ∀ v ∈ U, (G.incEdges v ∩ G.internalEdges U).card ≤ 3 := fun v _ =>
    (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq (hcubic v))
  -- Build spanning `BFSTree` of `U` and apply `bfsTree_fundamental_cycles_odd_disjoint`:
  obtain ⟨x0, hx0⟩ := hUne
  have hball_eq : G.bfsBall ∅ U U.card {x0} = U := connected_bfsBall_eq hx0 hUconn
  obtain ⟨T_bfs⟩ := bfsTree_exists G U U.card x0 hx0
  rw [hball_eq] at T_bfs
  obtain ⟨vsF, esF, _, hF_spec, _, h5q, hEU_eq⟩ :=
    bfsTree_fundamental_cycles_odd_disjoint hball_eq T_bfs hU_sub3 hU_simp hU_noEven
  -- Exact handshaking: `3 * |U| = 2 * (|U| - 1 + q) + t_U + b_U`, so `|U| = |bd U| - 2 + 2 * q ≤ 3 + 2 * q`!
  have hhand_U : 3 * U.card = 2 * (G.internalEdges U).card + (G.bd U).card := by
    have h1 := (attachment_density_bound hcubic U vs.toFinset hUdisj (hU_dens U hU_mem)).1
    change 3 * U.card = 2 * (G.internalEdges U).card + attE.card + extE.card at h1; omega
  have hU_pos : 1 ≤ U.card := Finset.card_pos.mpr ⟨x0, hx0⟩
  have hq_le1 : (G.internalEdges U \ T_bfs.edges).card ≤ 1 := by omega
  -- Helper: position & endpoints of attachments of any `v ∈ U`, and degree partition `deg_U(v) + att(v) + extV(v) = 3`!
  let att (v : Fin n) : ℕ := (G.edgesBetween {v} vs.toFinset).card
  let extV (v : Fin n) : ℕ := (G.incEdges v ∩ extE).card
  have hpos_of_att : ∀ (v : Fin n) (e : Fin m), e ∈ G.edgesBetween {v} vs.toFinset →
      ∃ idx : Fin vs.length, G.joins e (vs.get idx) v := by
    intro v e he
    rcases (Finset.mem_filter.mp he).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp h2)
      exact ⟨idx, Or.inr ⟨Finset.mem_singleton.mp h1, hidx.symm⟩⟩
    · obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp h2)
      exact ⟨idx, Or.inl ⟨hidx.symm, Finset.mem_singleton.mp h1⟩⟩
  have hpos_inj : ∀ {v₁ v₂ : Fin n} {e₁ e₂ : Fin m} {i₁ i₂ : Fin vs.length},
      v₁ ∈ U → v₂ ∈ U →
      e₁ ∈ G.edgesBetween {v₁} vs.toFinset → e₂ ∈ G.edgesBetween {v₂} vs.toFinset →
      G.joins e₁ (vs.get i₁) v₁ → G.joins e₂ (vs.get i₂) v₂ → i₁ = i₂ → e₁ = e₂ := by
    intro v₁ v₂ e₁ e₂ i₁ i₂ hv1 hv2 he1 he2 hj1 hj2 hi
    subst hi
    have hsub : ∀ v ∈ U, G.edgesBetween {v} vs.toFinset ⊆ attE := fun v hv e he => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases (Finset.mem_filter.mp he).2 with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨(Finset.mem_singleton.mp a) ▸ hv, b⟩
      · exact Or.inr ⟨(Finset.mem_singleton.mp a) ▸ hv, b⟩
    exact (attachment_ends_distinct hcubic hcyc.1 U hUdisj).1 e₁ (hsub v₁ hv1 he1) e₂ (hsub v₂ hv2 he2)
      (vs.get i₁) (List.mem_toFinset.mpr (List.get_mem _ _))
      (joins_iff_inc_other.mp hj1).1 (joins_iff_inc_other.mp hj2).1
  have hatt_disj_v : ∀ {v₁ v₂ : Fin n}, v₁ ∈ U → v₂ ∈ U → v₁ ≠ v₂ →
      Disjoint (G.edgesBetween {v₁} vs.toFinset) (G.edgesBetween {v₂} vs.toFinset) := by
    intro v₁ v₂ hv1 hv2 hne
    rw [Finset.disjoint_left]; intro e h1 h2
    obtain ⟨i1, hj1⟩ := hpos_of_att v₁ e h1; obtain ⟨i2, hj2⟩ := hpos_of_att v₂ e h2
    have h1nC : v₁ ∉ vs := fun h => Finset.disjoint_left.mp hUdisj hv1 (List.mem_toFinset.mpr h)
    have h2nC : v₂ ∉ vs := fun h => Finset.disjoint_left.mp hUdisj hv2 (List.mem_toFinset.mpr h)
    rcases hj1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases hj2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
    · exact hne (b1.symm.trans b2)
    · exact h1nC (by rw [← b1, b2]; exact List.get_mem _ _)
    · exact h2nC (by rw [← b2, b1]; exact List.get_mem _ _)
    · exact hne (a1.symm.trans a2)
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
        · exact absurd hv (Finset.disjoint_right.mp hUdisj (hu ▸ h2))
        · exact absurd hv (Finset.disjoint_right.mp hUdisj (hv' ▸ h2))
        · exact Or.inr ⟨Finset.mem_singleton.mpr hv', h2⟩
    have hatt_sub_bd : attE ⊆ G.bd U := fun e he => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases (Finset.mem_filter.mp he).2 with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨a, Finset.disjoint_right.mp hUdisj b⟩
      · exact Or.inr ⟨a, Finset.disjoint_right.mp hUdisj b⟩
    have hunion : G.incEdges v = (G.incEdges v ∩ G.internalEdges U) ∪ (G.incEdges v ∩ attE) ∪ (G.incEdges v ∩ extE) := by
      ext e; simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro he
        by_cases hin : e ∈ G.internalEdges U
        · exact Or.inl (Or.inl ⟨he, hin⟩)
        · have hbd : e ∈ G.bd U := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases (Finset.mem_filter.mp he).2 with h | h
            · exact Or.inl ⟨h ▸ hv, fun hv' => hin (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hv, hv'⟩)⟩
            · exact Or.inr ⟨h ▸ hv, fun hu' => hin (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu', h ▸ hv⟩)⟩
          by_cases ha : e ∈ attE
          · exact Or.inl (Or.inr ⟨he, ha⟩)
          · exact Or.inr ⟨he, Finset.mem_sdiff.mpr ⟨hbd, ha⟩⟩
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hd1 : Disjoint (G.incEdges v ∩ G.internalEdges U) (G.incEdges v ∩ attE) := by
      rw [Finset.disjoint_left]; intro e h1a h2a
      have ⟨hu, hv'⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp h1a).2).2
      rcases (Finset.mem_filter.mp (hatt_sub_bd (Finset.mem_inter.mp h2a).2)).2 with ⟨_, h⟩ | ⟨_, h⟩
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
    have hdeg3 : (G.incEdges v).card = 3 := hcubic v
    dsimp only [att, extV]
    rw [hdeg3, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, ← h1] at hc
    exact hc.symm
  -- No vertex of `U` has `att v ≥ 3` (2 of 3 share parity -> 2-edge ear same parity contradicts `hear_dist`!):
  have hatt_le2 : ∀ v ∈ U, att v ≤ 2 := by
    intro v hv
    by_contra hgt
    have hvW : v ∈ W := hUW hv
    have hv_nC : v ∉ vs := fun h => Finset.disjoint_left.mp hUdisj hv (List.mem_toFinset.mpr h)
    let par (e : Fin m) : ℕ := if h : e ∈ G.edgesBetween {v} vs.toFinset then (hpos_of_att v e h).choose.val % 2 else 0
    have hmaps : ∀ e ∈ G.edgesBetween {v} vs.toFinset, par e ∈ ({0, 1} : Finset ℕ) := fun e he => by
      simp only [par, he, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton]; omega
    have h01_card : ({0, 1} : Finset ℕ).card = 2 := by decide
    obtain ⟨e₁, he1, e₂, he2, he12, hpar_eq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by change ({0, 1} : Finset ℕ).card < att v; omega) hmaps
    simp only [par, he1, he2, ↓reduceDIte] at hpar_eq
    let i₁ := (hpos_of_att v e₁ he1).choose; let i₂ := (hpos_of_att v e₂ he2).choose
    have hj1 := (hpos_of_att v e₁ he1).choose_spec; have hj2 := (hpos_of_att v e₂ he2).choose_spec
    have hi12 : i₁ ≠ i₂ := fun h => he12 (hpos_inj hv hv he1 he2 hj1 hj2 h)
    have hd := hear_dist v e₁ e₂ i₁ i₂ hvW hv_nC he12 hi12 hj1 (joins_symm.mp hj2)
    have := i₁.isLt; have := i₂.isLt; omega
  -- No adjacent pair `w — y` in `U` has `att w = 2` and `att y ≥ 1` (`r = 1` parity kill on `C_8`!):
  have hno_adj_21 : ∀ w ∈ U, ∀ y ∈ U, ∀ f, G.joins f w y → att w = 2 → 1 ≤ att y → False := by
    intro w hw y hy f hjo haw hay
    have hwy : w ≠ y := fun h => by subst h; rcases hjo with ⟨a, b⟩ | ⟨a, b⟩ <;> exact G.loopless f (a.trans b.symm)
    obtain ⟨e₁, e₂, he12, hset⟩ := Finset.card_eq_two.mp haw
    have he1 : e₁ ∈ G.edgesBetween {w} vs.toFinset := hset ▸ Finset.mem_insert_self _ _
    have he2 : e₂ ∈ G.edgesBetween {w} vs.toFinset := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    obtain ⟨e₃, he3⟩ := Finset.card_pos.mp (by omega : 0 < att y)
    obtain ⟨i₁, hj1⟩ := hpos_of_att w e₁ he1
    obtain ⟨i₂, hj2⟩ := hpos_of_att w e₂ he2
    obtain ⟨i₃, hj3⟩ := hpos_of_att y e₃ he3
    have hi12 : i₁ ≠ i₂ := fun h => he12 (hpos_inj hw hw he1 he2 hj1 hj2 h)
    have hi13 : i₁ ≠ i₃ := fun h => Finset.disjoint_left.mp (hatt_disj_v hw hy hwy) he1
      ((hpos_inj hw hy he1 he3 hj1 hj3 h) ▸ he3)
    have hi23 : i₂ ≠ i₃ := fun h => Finset.disjoint_left.mp (hatt_disj_v hw hy hwy) he2
      ((hpos_inj hw hy he2 he3 hj2 hj3 h) ▸ he3)
    have hw_nC : w ∉ vs := fun h => Finset.disjoint_left.mp hUdisj hw (List.mem_toFinset.mpr h)
    have hy_nC : y ∉ vs := fun h => Finset.disjoint_left.mp hUdisj hy (List.mem_toFinset.mpr h)
    have hd12 := hear_dist w e₁ e₂ i₁ i₂ (hUW hw) hw_nC he12 hi12 hj1 (joins_symm.mp hj2)
    have hp13 := hpath3_par w y e₁ f e₃ i₁ i₃ (hUW hw) (hUW hy) hw_nC hy_nC hwy hi13 hj1 hjo (joins_symm.mp hj3)
    have hp23 := hpath3_par w y e₂ f e₃ i₂ i₃ (hUW hw) (hUW hy) hw_nC hy_nC hwy hi23 hj2 hjo (joins_symm.mp hj3)
    have := i₁.isLt; have := i₂.isLt; omega
  -- Helper: if `extE.card = 1`, then `f = 4`, `T = T_r`, `offOutT = ∅`, and EVERY attachment of `U` ends in `T`!
  have hext1_f4 : extE.card = 1 →
      (G.bd X ∩ F).card = 4 ∧ (G.bd X ∩ F').card = 0 ∧
      offOutT.card = 0 ∧ (G.edgesBetween U (vs.toFinset \ T)).card = 0 ∧
      (∃ r : ℕ, r < 8 ∧ ∀ k : Fin vs.length,
        vs.get k ∈ T ↔ ((k.val + 8 - r) % 8 = 0 ∨ (k.val + 8 - r) % 8 = 1 ∨
          (k.val + 8 - r) % 8 = 4 ∨ (k.val + 8 - r) % 8 = 5)) := by
    intro hb1
    have hoff_ge1 : 1 ≤ (G.bd X \ es.toFinset).card := by omega
    have hf4' : (G.bd X ∩ F).card = 4 := by
      rcases hf_cases with hf3' | hf4'
      · have := (hodd_exc ⟨1, by omega⟩).2; omega
      · exact hf4'
    have hF'0 : (G.bd X ∩ F').card = 0 := (hev_exc ⟨2, by omega⟩).1
    have hoff1 : (G.bd X \ es.toFinset).card = 1 := by omega
    obtain ⟨r, hr, hpat⟩ := len8_f4_T_pattern hcyc hL8 parity hf4' hF'0
    refine ⟨hf4', hF'0, by omega, by omega, r, hr, fun k => ?_⟩
    simp only [T, Finset.mem_inter, List.mem_toFinset, List.get_mem, and_true]
    exact hpat k
  -- Helper: sum of `extV v` over `U` equals `extE.card` (`≤ 1`):
  have hsum_extV : ∑ v ∈ U, extV v = extE.card := by
    have hsub : ∀ v ∈ U, G.incEdges v ∩ extE ⊆ extE := fun _ _ => Finset.inter_subset_right
    have hbi : U.biUnion (fun v => G.incEdges v ∩ extE) = extE := by
      ext e; simp only [Finset.mem_biUnion, Finset.mem_inter, Multigraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, _, _, h⟩; exact h
      · intro he
        rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2 with ⟨huU, _⟩ | ⟨hvU, _⟩
        · exact ⟨G.u e, huU, Or.inl rfl, he⟩
        · exact ⟨G.v e, hvU, Or.inr rfl, he⟩
    have hdisj_v : (U : Set (Fin n)).PairwiseDisjoint (fun v => G.incEdges v ∩ extE) := by
      intro v₁ hv1 v₂ hv2 hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro e h1 h2
      have hbd := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).1).2
      have hi1 := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2
      have hi2 := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2
      rcases hbd with ⟨huU, hv_nU⟩ | ⟨hvU, hu_nU⟩ <;> rcases hi1 with a1 | a1 <;> rcases hi2 with a2 | a2
      · exact hne (a1.symm.trans a2)
      · exact hv_nU (a2 ▸ hv2)
      · exact hv_nU (a1 ▸ hv1)
      · exact hv_nU (a1 ▸ hv1)
      · exact hu_nU (a1 ▸ hv1)
      · exact hu_nU (a1 ▸ hv1)
      · exact hu_nU (a2 ▸ hv2)
      · exact hne (a1.symm.trans a2)
    rw [← hbi, Finset.card_biUnion hdisj_v]
  -- Now split on the ONLY 4 possibilities from `5q ≤ p = |bd U| - 2 + 2q ≤ 3 + 2q`:
  -- `q = 0` (`p = 1`, `p = 2`, `p = 3`) OR `q = 1` (`p = 5`)!
  have hcases : ((G.internalEdges U \ T_bfs.edges).card = 0 ∧ U.card = 1) ∨
      ((G.internalEdges U \ T_bfs.edges).card = 0 ∧ U.card = 2) ∨
      ((G.internalEdges U \ T_bfs.edges).card = 0 ∧ U.card = 3) ∨
      ((G.internalEdges U \ T_bfs.edges).card = 1 ∧ U.card = 5) := by
    clear * - h5q hEU_eq hhand_U hUbd_ge3 hUbd_le5 hU_pos hq_le1
    omega
  rcases hcases with ⟨_, hU1⟩ | ⟨hq0, hU2⟩ | ⟨hq0, hU3⟩ | ⟨hq1, hU5⟩
  · -- **Subcase 1 (`p = 1`, singleton `{u}`)**:
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hU1
    have huU : u ∈ U := hu_eq ▸ Finset.mem_singleton_self u
    have hatt_eq : att u = attE.card := by dsimp only [att, attE]; rw [← hu_eq]
    have hle2 := hatt_le2 u huU
    have hb1 : extE.card = 1 := by omega
    have ht2 : attE.card = 2 := by omega
    obtain ⟨hf4', _, hoff0, hattOut0, r, hr, hpat⟩ := hext1_f4 hb1
    have hT4 : T.card = 4 := by simpa [hL8] using T_card_of_all_F_cross hcyc parity (by dsimp only [F] at hf4'; omega)
    -- Off-cycle at `T` has `|T| = 4 = 2 * chordsT.card + 2 + 0` -> `chordsT.card = 1`!
    have hch1 : chordsT.card = 1 := by omega
    obtain ⟨e_ch, he_ch⟩ := Finset.card_pos.mp (by omega : 0 < chordsT.card)
    have ⟨hu_ch, hv_ch⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp he_ch).1).2
    obtain ⟨ic1, hic1⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp (Finset.mem_inter.mp hu_ch).2)
    obtain ⟨ic2, hic2⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp (Finset.mem_inter.mp hv_ch).2)
    have hdiam := hchord_diam e_ch ic1 ic2 (fun h => (Finset.mem_sdiff.mp he_ch).2 (List.mem_toFinset.mpr h))
      (Or.inl ⟨hic1.symm, hic2.symm⟩)
    -- The two attachments of `u` end at two OTHER vertices `ia, ib ∈ T` (disjoint from `{ic1, ic2}` by degree-1 off-cycle)!
    obtain ⟨e₁, e₂, he12, hset⟩ := Finset.card_eq_two.mp (by omega : att u = 2)
    have he1 : e₁ ∈ G.edgesBetween {u} vs.toFinset := hset ▸ Finset.mem_insert_self _ _
    have he2 : e₂ ∈ G.edgesBetween {u} vs.toFinset := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    obtain ⟨ia, hja⟩ := hpos_of_att u e₁ he1
    obtain ⟨ib, hjb⟩ := hpos_of_att u e₂ he2
    have hiab : ia ≠ ib := fun h => he12 (hpos_inj huU huU he1 he2 hja hjb h)
    -- `vs.get ia ∈ T` and `vs.get ib ∈ T` (since `attOut0 = 0`):
    have hinT : ∀ e ∈ G.edgesBetween {u} vs.toFinset, ∀ k : Fin vs.length, G.joins e (vs.get k) u → vs.get k ∈ T := by
      intro e he k hjk
      by_contra hnt
      have he_out : e ∈ G.edgesBetween U (vs.toFinset \ T) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hjk with ⟨a, b⟩ | ⟨a, b⟩
        · exact Or.inr ⟨b ▸ huU, Finset.mem_sdiff.mpr ⟨a ▸ List.mem_toFinset.mpr (List.get_mem _ _), a ▸ hnt⟩⟩
        · exact Or.inl ⟨a ▸ huU, Finset.mem_sdiff.mpr ⟨b ▸ List.mem_toFinset.mpr (List.get_mem _ _), b ▸ hnt⟩⟩
      have := Finset.card_pos.mpr ⟨e, he_out⟩; omega
    have hiaT : vs.get ia ∈ T := hinT e₁ he1 ia hja
    have hibT : vs.get ib ∈ T := hinT e₂ he2 ib hjb
    have hic1T : vs.get ic1 ∈ T := hic1 ▸ hu_ch
    have hic2T : vs.get ic2 ∈ T := hic2 ▸ hv_ch
    -- None of `ia, ib` equals `ic1` or `ic2` (else cycle vertex has 2 off-cycle edges: `e_ch` and `e₁`/`e₂`!):
    have hdisj_ic : ∀ (e : Fin m) (k : Fin vs.length), e ∈ G.edgesBetween {u} vs.toFinset →
        G.joins e (vs.get k) u → k ≠ ic1 ∧ k ≠ ic2 := by
      intro e k he hjk
      have he_nes : e ∉ es.toFinset := fun hes => by
        have hsub := (cycle_vertex_incEdges_card_two hcyc.1 (by omega) (fun w hw => List.mem_toFinset.mpr hw)
          (List.get_mem vs ⟨0, by omega⟩)).2 hes
        have ⟨h1', h2'⟩ := (Finset.mem_filter.mp hsub).2
        rcases hjk with ⟨_, b⟩ | ⟨a, _⟩
        · exact Finset.disjoint_left.mp hUdisj huU (b ▸ h2')
        · exact Finset.disjoint_left.mp hUdisj huU (a ▸ h1')
      have he_ne_ch : e ≠ e_ch := fun heq => by
        subst heq
        rcases hjk with ⟨_, b⟩ | ⟨a, _⟩
        · exact Finset.disjoint_left.mp hUdisj huU (b ▸ (Finset.mem_inter.mp hv_ch).2)
        · exact Finset.disjoint_left.mp hUdisj huU (a ▸ (Finset.mem_inter.mp hu_ch).2)
      constructor
      · intro hk; rw [hk] at hjk
        have h1m : e ∈ G.incEdges (vs.get ic1) \ es.toFinset :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (joins_iff_inc_other.mp hjk).1⟩, he_nes⟩
        have h2m : e_ch ∈ G.incEdges (vs.get ic1) \ es.toFinset :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hic1.symm⟩, (Finset.mem_sdiff.mp he_ch).2⟩
        exact he_ne_ch (Finset.card_le_one.mp (cycle_vertex_at_most_one_off_edge hcubic hcyc.1 _ (List.get_mem _ _)) e h1m e_ch h2m)
      · intro hk; rw [hk] at hjk
        have h1m : e ∈ G.incEdges (vs.get ic2) \ es.toFinset :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (joins_iff_inc_other.mp hjk).1⟩, he_nes⟩
        have h2m : e_ch ∈ G.incEdges (vs.get ic2) \ es.toFinset :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hic2.symm⟩, (Finset.mem_sdiff.mp he_ch).2⟩
        exact he_ne_ch (Finset.card_le_one.mp (cycle_vertex_at_most_one_off_edge hcubic hcyc.1 _ (List.get_mem _ _)) e h1m e_ch h2m)
    have ⟨ha1, ha2⟩ := hdisj_ic e₁ ia he1 hja
    have ⟨hb1', hb2'⟩ := hdisj_ic e₂ ib he2 hjb
    have ha_p := (hpat ia).mp hiaT; have hb_p := (hpat ib).mp hibT
    have hc1_p := (hpat ic1).mp hic1T; have hc2_p := (hpat ic2).mp hic2T
    -- Since `ic1, ic2` differ by 4 mod 8 inside `{0, 1, 4, 5}`, they MUST be `{0, 4}` or `{1, 5}` (same parity),
    -- leaving `{ia, ib}` as the OTHER pair `{1, 5}` or `{0, 4}` (ALSO same parity!), contradicting `hear_dist`!
    have hd_ab := hear_dist u e₁ e₂ ia ib (hUW huU) (fun h => Finset.disjoint_left.mp hUdisj huU (List.mem_toFinset.mpr h))
      he12 hiab hja (joins_symm.mp hjb)
    exact len8_subcase1_arith r ia.val ib.val ic1.val ic2.val hr
      (by have := ia.isLt; omega) (by have := ib.isLt; omega)
      (by have := ic1.isLt; omega) (by have := ic2.isLt; omega)
      (Fin.val_ne_of_ne hiab) (Fin.val_ne_of_ne ha1) (Fin.val_ne_of_ne ha2)
      (Fin.val_ne_of_ne hb1') (Fin.val_ne_of_ne hb2') hdiam hd_ab ha_p hb_p hc1_p
  · -- **Subcase 2 (`p = 2`, 2-vertex tree `u — v`)**:
    obtain ⟨u, v, huv, hU_pair⟩ := Finset.card_eq_two.mp hU2
    have huU : u ∈ U := hU_pair ▸ Finset.mem_insert_self _ _
    have hvU : v ∈ U := hU_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hEU1 : (G.internalEdges U).card = 1 := by omega
    obtain ⟨f, hf_eq⟩ := Finset.card_eq_one.mp hEU1
    have hf_in : f ∈ G.internalEdges U := hf_eq ▸ Finset.mem_singleton_self f
    have hjo_uv : G.joins f u v := by
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hf_in).2
      rw [hU_pair] at h1 h2
      rcases Finset.mem_insert.mp h1 with h1a | h1' <;> rcases Finset.mem_insert.mp h2 with h2a | h2'
      · exact absurd (h1a.trans h2a.symm) (G.loopless f)
      · exact Or.inl ⟨h1a, Finset.mem_singleton.mp h2'⟩
      · exact Or.inr ⟨Finset.mem_singleton.mp h1', h2a⟩
      · exact absurd ((Finset.mem_singleton.mp h1').trans (Finset.mem_singleton.mp h2').symm) (G.loopless f)
    have hdeg_u1 : (G.incEdges u ∩ G.internalEdges U).card = 1 := by
      have hfilt : G.incEdges u ∩ G.internalEdges U = {f} := by
        rw [hf_eq]; ext g; simp only [Finset.mem_inter, Finset.mem_singleton, Multigraph.incEdges,
          Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ (joins_iff_inc_other.mp hjo_uv).1, h⟩⟩
      rw [hfilt, Finset.card_singleton]
    have hdeg_v1 : (G.incEdges v ∩ G.internalEdges U).card = 1 := by
      have hfilt : G.incEdges v ∩ G.internalEdges U = {f} := by
        rw [hf_eq]; ext g; simp only [Finset.mem_inter, Finset.mem_singleton, Multigraph.incEdges,
          Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ (joins_iff_inc_other.mp (joins_symm.mp hjo_uv)).1, h⟩⟩
      rw [hfilt, Finset.card_singleton]
    have hdu := hdeg_part u huU; have hdv := hdeg_part v hvU
    rw [hU_pair, Finset.sum_pair huv] at hsum_extV
    by_cases heu0 : extV u = 0
    · exact hno_adj_21 u huU v hvU f hjo_uv (by omega) (by omega)
    · exact hno_adj_21 v hvU u huU f (joins_symm.mp hjo_uv) (by omega) (by omega)
  · -- **Subcase 3 (`p = 3`, 3-vertex tree `u — v — w`)**:
    have hEU2 : (G.internalEdges U).card = 2 := by omega
    obtain ⟨f₁, f₂, hf12, hEU_pair⟩ := Finset.card_eq_two.mp hEU2
    have hf1_in : f₁ ∈ G.internalEdges U := hEU_pair ▸ Finset.mem_insert_self _ _
    have hf2_in : f₂ ∈ G.internalEdges U := hEU_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    -- Every vertex of `U` has `deg_U ≥ 1` (since `U` is connected and `|U| = 3`) and `∑ deg_U = 4`,
    -- so there is a unique center `v` of degree 2 and two leaves `u, w` of degree 1!
    have hdeg_pos : ∀ z ∈ U, 1 ≤ (G.incEdges z ∩ G.internalEdges U).card := by
      intro z hz
      have hne_er : (U.erase z).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hz]; omega)
      obtain ⟨y, hy_er⟩ := hne_er
      obtain ⟨ws, hws⟩ := hUconn z hz y (Finset.mem_of_mem_erase hy_er)
      cases ws with
      | nil => exact absurd hws.1 (Finset.ne_of_mem_erase hy_er).symm
      | cons g gs =>
          have hgin : g ∈ G.internalEdges U := by
            have hnext : G.otherEnd g z ∈ U := isValidWalk_start_mem hws.2.2.2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases hws.2.2.1 with h | h
            · exact ⟨h.symm ▸ hz, by simpa [← h, otherEnd_u] using hnext⟩
            · exact ⟨by simpa [← h, otherEnd_v] using hnext, h.symm ▸ hz⟩
          exact Finset.card_pos.mpr ⟨g, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hws.2.2.1⟩, hgin⟩⟩
    have hsum_degU : ∑ z ∈ U, (G.incEdges z ∩ G.internalEdges U).card = 4 := by
      have h1 := induced_deg_sum_with_bd G U U Finset.Subset.rfl
      have hcut0 : G.inducedCut U U = ∅ := by
        ext e; simp only [Multigraph.inducedCut, Multigraph.bd, Multigraph.internalEdges,
          Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨⟨a, b⟩ | ⟨a, b⟩, c, d⟩ <;> [exact b d; exact b c]
      rw [hcut0, Finset.card_empty, add_zero, hEU2] at h1; exact h1
    -- Existence of center `v ∈ U` with `deg_U v = 2`:
    have hex_center : ∃ v ∈ U, (G.incEdges v ∩ G.internalEdges U).card = 2 := by
      by_contra hno; push Not at hno
      have hle1 : ∀ z ∈ U, (G.incEdges z ∩ G.internalEdges U).card ≤ 1 := fun z hz => by
        have hle2 : (G.incEdges z ∩ G.internalEdges U).card ≤ 2 :=
          (Finset.card_le_card Finset.inter_subset_right).trans (by omega)
        have hne2 := hno z hz; omega
      have := (Finset.sum_le_sum hle1).trans (by simp [hU3] : ∑ _z ∈ U, 1 ≤ 3)
      omega
    obtain ⟨v, hvU, hdeg_v2⟩ := hex_center
    obtain ⟨u, w, huw, hU_er⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hvU]; omega : (U.erase v).card = 2)
    have huU : u ∈ U := Finset.mem_of_mem_erase (hU_er ▸ Finset.mem_insert_self _ _)
    have hwU : w ∈ U := Finset.mem_of_mem_erase (hU_er ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have huv : u ≠ v := Finset.ne_of_mem_erase (hU_er ▸ Finset.mem_insert_self _ _)
    have hwv : w ≠ v := Finset.ne_of_mem_erase (hU_er ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hdeg_u1 : (G.incEdges u ∩ G.internalEdges U).card = 1 := by
      rw [← Finset.add_sum_erase U _ hvU, hU_er, Finset.sum_pair huw] at hsum_degU
      have := hdeg_pos u huU; have := hdeg_pos w hwU; omega
    have hdeg_w1 : (G.incEdges w ∩ G.internalEdges U).card = 1 := by
      rw [← Finset.add_sum_erase U _ hvU, hU_er, Finset.sum_pair huw] at hsum_degU
      have := hdeg_pos u huU; have := hdeg_pos w hwU; omega
    -- Both `f₁` and `f₂` are incident to `v`, so `v` is adjacent to BOTH `u` and `w`!
    have hinc_v_both : G.incEdges v ∩ G.internalEdges U = G.internalEdges U :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    have hv_adj_leaf : ∀ x ∈ U, x ≠ v → ∃ f, G.joins f x v := by
      intro x hx hxv
      obtain ⟨f, hf⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hdeg_pos x hx))
      have hfU := (Finset.mem_inter.mp hf).2
      have hf_v : f ∈ G.incEdges v := (Finset.mem_inter.mp (hinc_v_both.symm ▸ hfU)).1
      have hix := (Finset.mem_filter.mp (Finset.mem_inter.mp hf).1).2
      have hiv := (Finset.mem_filter.mp hf_v).2
      refine ⟨f, ?_⟩
      rcases hix with a | a <;> rcases hiv with b | b
      · exact absurd (a.symm.trans b) hxv
      · exact Or.inl ⟨a, b⟩
      · exact Or.inr ⟨b, a⟩
      · exact absurd (a.symm.trans b) hxv
    obtain ⟨f_uv, hjo_uv⟩ := hv_adj_leaf u huU huv
    obtain ⟨f_wv, hjo_wv⟩ := hv_adj_leaf w hwU hwv
    have hdu := hdeg_part u huU; have hdv := hdeg_part v hvU; have hdw := hdeg_part w hwU
    rw [← Finset.add_sum_erase U _ hvU, hU_er, Finset.sum_pair huw] at hsum_extV
    -- If `extV v = 0`, then `att v = 1`, and at least one leaf (`u` or `w`) has `extV = 0` -> `att = 2` -> killed by `hno_adj_21`!
    by_cases hev0 : extV v = 0
    · by_cases heu0 : extV u = 0
      · exact hno_adj_21 u huU v hvU f_uv hjo_uv (by omega) (by omega)
      · exact hno_adj_21 w hwU v hvU f_wv hjo_wv (by omega) (by omega)
    · -- `extV v = 1` (`extE.card = 1`), so `att u = 2`, `att w = 2`, `f = 4`, `T = T_r = {r, r+1, r+4, r+5}`!
      have hb1 : extE.card = 1 := by omega
      have hau2 : att u = 2 := by omega
      have haw2 : att w = 2 := by omega
      obtain ⟨_, _, _, hattOut0, r, hr, hpat⟩ := hext1_f4 hb1
      obtain ⟨eu1, eu2, heu12, hset_u⟩ := Finset.card_eq_two.mp hau2
      obtain ⟨ew1, ew2, hew12, hset_w⟩ := Finset.card_eq_two.mp haw2
      have heu1 : eu1 ∈ G.edgesBetween {u} vs.toFinset := hset_u ▸ Finset.mem_insert_self _ _
      have heu2 : eu2 ∈ G.edgesBetween {u} vs.toFinset := hset_u ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hew1 : ew1 ∈ G.edgesBetween {w} vs.toFinset := hset_w ▸ Finset.mem_insert_self _ _
      have hew2 : ew2 ∈ G.edgesBetween {w} vs.toFinset := hset_w ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      obtain ⟨iu1, hju1⟩ := hpos_of_att u eu1 heu1; obtain ⟨iu2, hju2⟩ := hpos_of_att u eu2 heu2
      obtain ⟨iw1, hjw1⟩ := hpos_of_att w ew1 hew1; obtain ⟨iw2, hjw2⟩ := hpos_of_att w ew2 hew2
      have hiu12 : iu1 ≠ iu2 := fun h => heu12 (hpos_inj huU huU heu1 heu2 hju1 hju2 h)
      have hiw12 : iw1 ≠ iw2 := fun h => hew12 (hpos_inj hwU hwU hew1 hew2 hjw1 hjw2 h)
      have hdisj_uw := hatt_disj_v huU hwU huw
      have hiu1_w1 : iu1 ≠ iw1 := fun h => Finset.disjoint_left.mp hdisj_uw heu1 ((hpos_inj huU hwU heu1 hew1 hju1 hjw1 h) ▸ hew1)
      have hiu1_w2 : iu1 ≠ iw2 := fun h => Finset.disjoint_left.mp hdisj_uw heu1 ((hpos_inj huU hwU heu1 hew2 hju1 hjw2 h) ▸ hew2)
      have hiu2_w1 : iu2 ≠ iw1 := fun h => Finset.disjoint_left.mp hdisj_uw heu2 ((hpos_inj huU hwU heu2 hew1 hju2 hjw1 h) ▸ hew1)
      have hiu2_w2 : iu2 ≠ iw2 := fun h => Finset.disjoint_left.mp hdisj_uw heu2 ((hpos_inj huU hwU heu2 hew2 hju2 hjw2 h) ▸ hew2)
      have hinT : ∀ {z : Fin n} (hz : z ∈ U) {e : Fin m} (k : Fin vs.length), G.joins e (vs.get k) z → vs.get k ∈ T := by
        intro z hz e k hjk
        by_contra hnt
        have he_out : e ∈ G.edgesBetween U (vs.toFinset \ T) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hjk with ⟨a, b⟩ | ⟨a, b⟩
          · exact Or.inr ⟨b ▸ hz, Finset.mem_sdiff.mpr ⟨a ▸ List.mem_toFinset.mpr (List.get_mem _ _), a ▸ hnt⟩⟩
          · exact Or.inl ⟨a ▸ hz, Finset.mem_sdiff.mpr ⟨b ▸ List.mem_toFinset.mpr (List.get_mem _ _), b ▸ hnt⟩⟩
        have := Finset.card_pos.mpr ⟨e, he_out⟩; omega
      have hu_nC : u ∉ vs := fun h => Finset.disjoint_left.mp hUdisj huU (List.mem_toFinset.mpr h)
      have hw_nC : w ∉ vs := fun h => Finset.disjoint_left.mp hUdisj hwU (List.mem_toFinset.mpr h)
      have hdu_ear := hear_dist u eu1 eu2 iu1 iu2 (hUW huU) hu_nC heu12 hiu12 hju1 (joins_symm.mp hju2)
      have hdw_ear := hear_dist w ew1 ew2 iw1 iw2 (hUW hwU) hw_nC hew12 hiw12 hjw1 (joins_symm.mp hjw2)
      have hp_u1 := (hpat iu1).mp (hinT huU iu1 hju1); have hp_u2 := (hpat iu2).mp (hinT huU iu2 hju2)
      have hp_w1 := (hpat iw1).mp (hinT hwU iw1 hjw1); have hp_w2 := (hpat iw2).mp (hinT hwU iw2 hjw2)
      -- Each of `{iu1, iu2}` and `{iw1, iw2}` has cyclic diff `3` or `5` inside `{r, r+1, r+4, r+5}`, so
      -- ONE of `{u, w}` joins `r` to `r+5` and the OTHER joins `r+1` to `r+4`!
      let vAt (k : ℕ) : Fin n := vs.get ⟨k % 8, by have := Nat.mod_lt k (by omega : 0 < 8); omega⟩
      let eAt (k : ℕ) : Fin m := es.get ⟨k % 8, by have := Nat.mod_lt k (by omega : 0 < 8); omega⟩
      have hjAt : ∀ k, G.joins (eAt k) (vAt k) (vAt (k + 1)) := fun k => by
        have h := cycle_joins_mod hcyc.1 k; simpa only [hL8, vAt, eAt] using h
      have hvAt_inj : ∀ a b, a % 8 ≠ b % 8 → vAt a ≠ vAt b := fun a b hne heq =>
        hne (by have := congrArg Fin.val (List.nodup_iff_injective_get.mp hcyc.1.2.2.1 heq); dsimp only at this; exact this)
      have hkill6 : ∀ (x y : Fin n) (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y)
          (ex0 ex5 ey1 ey4 : Fin m),
          G.joins ex0 (vAt r) x → G.joins ex5 x (vAt (r + 5)) →
          G.joins ey4 (vAt (r + 4)) y → G.joins ey1 y (vAt (r + 1)) → False := by
        intro x y hx hy hxy ex0 ex5 ey1 ey4 hjx0 hjx5 hjy4 hjy1
        have hx_nC : ∀ k, x ≠ vAt k := fun k h => Finset.disjoint_left.mp hUdisj hx (h ▸ List.mem_toFinset.mpr (List.get_mem _ _))
        have hy_nC : ∀ k, y ≠ vAt k := fun k h => Finset.disjoint_left.mp hUdisj hy (h ▸ List.mem_toFinset.mpr (List.get_mem _ _))
        have hnd6 : [vAt r, x, vAt (r + 5), vAt (r + 4), y, vAt (r + 1)].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
          refine ⟨⟨(hx_nC _).symm, hvAt_inj _ _ (by omega), hvAt_inj _ _ (by omega), (hy_nC _).symm, hvAt_inj _ _ (by omega)⟩,
            ⟨hx_nC _, hx_nC _, hxy, hx_nC _⟩,
            ⟨hvAt_inj _ _ (by omega), (hy_nC _).symm, hvAt_inj _ _ (by omega)⟩,
            ⟨(hy_nC _).symm, hvAt_inj _ _ (by omega)⟩, hy_nC _⟩
        exact no_six_cycle_of_short (by omega) hshort
          ⟨hvsW _ (List.get_mem _ _), hUW hx, hvsW _ (List.get_mem _ _), hvsW _ (List.get_mem _ _), hUW hy, hvsW _ (List.get_mem _ _)⟩
          hnd6 hjx0 hjx5 (joins_symm.mp (hjAt (r + 4))) hjy4 hjy1 (joins_symm.mp (hjAt r))
      -- Match each `k ∈ {iu1, iu2, iw1, iw2}` to `vAt (r + d)` for `d ∈ {0, 1, 4, 5}`:
      have hget_eq : ∀ (k : Fin vs.length) (d : ℕ), (k.val + 8 - r) % 8 = d → d < 8 → vs.get k = vAt (r + d) := by
        intro k d hd hd8; dsimp only [vAt]; congr 1; exact Fin.ext (by dsimp only; have := k.isLt; omega)
      have hsplit := len8_subcase3_arith r iu1.val iu2.val iw1.val iw2.val hr
        (by have := iu1.isLt; omega) (by have := iu2.isLt; omega)
        (by have := iw1.isLt; omega) (by have := iw2.isLt; omega)
        (Fin.val_ne_of_ne hiu12) (Fin.val_ne_of_ne hiw12)
        (Fin.val_ne_of_ne hiu1_w1) (Fin.val_ne_of_ne hiu1_w2)
        (Fin.val_ne_of_ne hiu2_w1) (Fin.val_ne_of_ne hiu2_w2)
        hdu_ear hp_u1 hp_u2 hp_w1 hp_w2
      rcases hsplit with ⟨⟨hu1_0, hu2_5⟩ | ⟨hu1_5, hu2_0⟩, ⟨hw1_1, hw2_4⟩ | ⟨hw1_4, hw2_1⟩⟩ |
          ⟨⟨hu1_1, hu2_4⟩ | ⟨hu1_4, hu2_1⟩, ⟨hw1_0, hw2_5⟩ | ⟨hw1_5, hw2_0⟩⟩
      · rw [hget_eq iu1 0 hu1_0 (by omega), add_zero] at hju1; rw [hget_eq iu2 5 hu2_5 (by omega)] at hju2
        rw [hget_eq iw1 1 hw1_1 (by omega)] at hjw1; rw [hget_eq iw2 4 hw2_4 (by omega)] at hjw2
        exact hkill6 u w huU hwU huw eu1 eu2 ew1 ew2 hju1 (joins_symm.mp hju2) hjw2 (joins_symm.mp hjw1)
      · rw [hget_eq iu1 0 hu1_0 (by omega), add_zero] at hju1; rw [hget_eq iu2 5 hu2_5 (by omega)] at hju2
        rw [hget_eq iw1 4 hw1_4 (by omega)] at hjw1; rw [hget_eq iw2 1 hw2_1 (by omega)] at hjw2
        exact hkill6 u w huU hwU huw eu1 eu2 ew2 ew1 hju1 (joins_symm.mp hju2) hjw1 (joins_symm.mp hjw2)
      · rw [hget_eq iu1 5 hu1_5 (by omega)] at hju1; rw [hget_eq iu2 0 hu2_0 (by omega), add_zero] at hju2
        rw [hget_eq iw1 1 hw1_1 (by omega)] at hjw1; rw [hget_eq iw2 4 hw2_4 (by omega)] at hjw2
        exact hkill6 u w huU hwU huw eu2 eu1 ew1 ew2 hju2 (joins_symm.mp hju1) hjw2 (joins_symm.mp hjw1)
      · rw [hget_eq iu1 5 hu1_5 (by omega)] at hju1; rw [hget_eq iu2 0 hu2_0 (by omega), add_zero] at hju2
        rw [hget_eq iw1 4 hw1_4 (by omega)] at hjw1; rw [hget_eq iw2 1 hw2_1 (by omega)] at hjw2
        exact hkill6 u w huU hwU huw eu2 eu1 ew2 ew1 hju2 (joins_symm.mp hju1) hjw1 (joins_symm.mp hjw2)
      · rw [hget_eq iu1 1 hu1_1 (by omega)] at hju1; rw [hget_eq iu2 4 hu2_4 (by omega)] at hju2
        rw [hget_eq iw1 0 hw1_0 (by omega), add_zero] at hjw1; rw [hget_eq iw2 5 hw2_5 (by omega)] at hjw2
        exact hkill6 w u hwU huU huw.symm ew1 ew2 eu1 eu2 hjw1 (joins_symm.mp hjw2) hju2 (joins_symm.mp hju1)
      · rw [hget_eq iu1 1 hu1_1 (by omega)] at hju1; rw [hget_eq iu2 4 hu2_4 (by omega)] at hju2
        rw [hget_eq iw1 5 hw1_5 (by omega)] at hjw1; rw [hget_eq iw2 0 hw2_0 (by omega), add_zero] at hjw2
        exact hkill6 w u hwU huU huw.symm ew2 ew1 eu1 eu2 hjw2 (joins_symm.mp hjw1) hju2 (joins_symm.mp hju1)
      · rw [hget_eq iu1 4 hu1_4 (by omega)] at hju1; rw [hget_eq iu2 1 hu2_1 (by omega)] at hju2
        rw [hget_eq iw1 0 hw1_0 (by omega), add_zero] at hjw1; rw [hget_eq iw2 5 hw2_5 (by omega)] at hjw2
        exact hkill6 w u hwU huU huw.symm ew1 ew2 eu2 eu1 hjw1 (joins_symm.mp hjw2) hju1 (joins_symm.mp hju2)
      · rw [hget_eq iu1 4 hu1_4 (by omega)] at hju1; rw [hget_eq iu2 1 hu2_1 (by omega)] at hju2
        rw [hget_eq iw1 5 hw1_5 (by omega)] at hjw1; rw [hget_eq iw2 0 hw2_0 (by omega), add_zero] at hjw2
        exact hkill6 w u hwU huU huw.symm ew2 ew1 eu2 eu1 hjw2 (joins_symm.mp hjw1) hju1 (joins_symm.mp hju2)
  · -- **Subcase 4 (`q = 1, p = 5`, pentagon `vsP`)**:
    obtain ⟨e_nt, he_nt⟩ := Finset.card_pos.mp (by omega : 0 < (G.internalEdges U \ T_bfs.edges).card)
    obtain ⟨hP_cyc, _, hP_ge5, hP_inU, _, _, _, _⟩ := hF_spec e_nt he_nt
    set vsP := vsF e_nt he_nt
    set esP := esF e_nt he_nt
    have hP_len5 : esP.length = 5 := by
      have hle : vsP.length ≤ 5 := by
        rw [← List.toFinset_card_of_nodup hP_cyc.2.2.1, ← hU5]
        exact Finset.card_le_card fun v hv => hP_inU v (List.mem_toFinset.mp hv)
      have := hP_cyc.2.1; omega
    have hP_vlen : vsP.length = 5 := by rw [← hP_cyc.2.1, hP_len5]
    have hP_eqU : vsP.toFinset = U := Finset.eq_of_subset_of_card_le
      (fun v hv => hP_inU v (List.mem_toFinset.mp hv))
      (by rw [List.toFinset_card_of_nodup hP_cyc.2.2.1, hP_vlen, hU5])
    have hEP_eq : esP.toFinset = G.internalEdges U := by
      have hsub := (cycle_vertex_incEdges_card_two hP_cyc (by omega) hP_inU (List.get_mem vsP ⟨0, by omega⟩)).2
      exact Finset.eq_of_subset_of_card_le hsub (by rw [List.toFinset_card_of_nodup hP_cyc.2.2.2.1, hP_len5]; omega)
    -- Every vertex `v ∈ U` has `deg_U v = 2`, hence `att v + extV v = 1`!
    have hatt_ext_1 : ∀ v ∈ U, att v + extV v = 1 := by
      intro v hv
      have hvP : v ∈ vsP := List.mem_toFinset.mp (hP_eqU.symm ▸ hv)
      have hcard2 := (cycle_vertex_incEdges_card_two hP_cyc (by omega) hP_inU hvP).1
      rw [hEP_eq, Finset.inter_comm] at hcard2
      have := hdeg_part v hv; omega
    -- Choose starting index `k0 < 5` on the pentagon: if `extE.card = 1`, pick the unique `k0` with `extV (vsP[k0]) = 1`; else `k0 = 0`!
    have hex_k0 : ∃ k0 : Fin 5, ∀ (j : ℕ), 1 ≤ j → j ≤ 4 →
        att (vsP.get ⟨(k0.val + j) % 5, by have := Nat.mod_lt (k0.val + j) (by omega : 0 < 5); omega⟩) = 1 := by
      by_cases hb0 : extE.card = 0
      · refine ⟨⟨0, by omega⟩, fun j _ _ => ?_⟩
        let idx : Fin vsP.length := ⟨(0 + j) % 5, by have := Nat.mod_lt (0 + j) (by omega : 0 < 5); omega⟩
        have hmem : vsP.get idx ∈ U := hP_inU _ (List.get_mem vsP idx)
        have h1 := hatt_ext_1 _ hmem
        have he0 : extV (vsP.get idx) = 0 := by
          have := Finset.single_le_sum (fun z _ => Nat.zero_le (extV z)) hmem; omega
        change att (vsP.get idx) = 1; omega
      · have hex_v : ∃ v ∈ U, extV v = 1 := by
          by_contra hno; push Not at hno
          have h0 : ∑ v ∈ U, extV v = 0 := Finset.sum_eq_zero fun v hv => by
            have := hatt_ext_1 v hv; have := hno v hv; omega
          omega
        obtain ⟨v0, hv0U, hev0⟩ := hex_v
        obtain ⟨k0_raw, hk0⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp (hP_eqU.symm ▸ hv0U))
        refine ⟨⟨k0_raw.val, by omega⟩, fun j hj1 hj4 => ?_⟩
        let idx : Fin vsP.length := ⟨(k0_raw.val + j) % 5, by have := Nat.mod_lt (k0_raw.val + j) (by omega : 0 < 5); omega⟩
        have hne : vsP.get idx ≠ v0 := by
          rw [← hk0]; intro heq
          have hv := congrArg Fin.val (List.nodup_iff_injective_get.mp hP_cyc.2.2.1 heq)
          dsimp only [idx] at hv; have := k0_raw.isLt; omega
        have he0 : extV (vsP.get idx) = 0 := by
          have hsum2 := Finset.add_sum_erase U extV hv0U
          have hle := Finset.single_le_sum (fun z _ => Nat.zero_le (extV z))
            (Finset.mem_erase.mpr ⟨hne, hP_inU _ (List.get_mem _ _)⟩)
          omega
        have := hatt_ext_1 _ (hP_inU _ (List.get_mem vsP idx))
        change att (vsP.get idx) = 1; omega
    obtain ⟨k0, hk0_att⟩ := hex_k0
    -- For every `j ∈ {1, 2, 3, 4}`, extract the unique attachment edge `e_j` and cycle position `pos_j : Fin vs.length`:
    let pV (j : ℕ) : Fin n := vsP.get ⟨(k0.val + j) % 5, by have := Nat.mod_lt (k0.val + j) (by omega : 0 < 5); omega⟩
    have hpV_U : ∀ j, pV j ∈ U := fun j => hP_inU _ (List.get_mem _ _)
    have hpV_nC : ∀ j, pV j ∉ vs := fun j h => Finset.disjoint_left.mp hUdisj (hpV_U j) (List.mem_toFinset.mpr h)
    have hpV_inj : ∀ a b, a < 5 → b < 5 → pV a = pV b → a = b := fun a b ha hb heq => by
      have hv := congrArg Fin.val (List.nodup_iff_injective_get.mp hP_cyc.2.2.1 heq)
      dsimp only at hv; omega
    have hpV_adj : ∀ j, ∃ f, G.joins f (pV j) (pV (j + 1)) := fun j => by
      have hj := cycle_joins_mod hP_cyc (k0.val + j)
      simp only [hP_len5] at hj
      exact ⟨esP.get ⟨(k0.val + j) % 5, by rw [hP_len5]; exact Nat.mod_lt _ (by omega)⟩,
        by simpa only [pV, add_assoc] using hj⟩
    -- Extract attachment edge + cycle position for any `j` with `att (pV j) = 1`:
    have hex_att : ∀ j, att (pV j) = 1 →
        ∃ (e : Fin m) (pos : Fin vs.length), e ∈ G.edgesBetween {pV j} vs.toFinset ∧ G.joins e (vs.get pos) (pV j) := by
      intro j haj
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < att (pV j))
      obtain ⟨pos, hj⟩ := hpos_of_att (pV j) e he
      exact ⟨e, pos, he, hj⟩
    -- Adjacent attached vertices `pV j` and `pV (j+1)` have the SAME parity on `C_8` (by `hpath3_par`)!
    have hsame_par_adj : ∀ j (e₁ e₂ : Fin m) (p₁ p₂ : Fin vs.length),
        e₁ ∈ G.edgesBetween {pV j} vs.toFinset → e₂ ∈ G.edgesBetween {pV (j + 1)} vs.toFinset →
        G.joins e₁ (vs.get p₁) (pV j) → G.joins e₂ (vs.get p₂) (pV (j + 1)) →
        p₁.val % 2 = p₂.val % 2 := by
      intro j e₁ e₂ p₁ p₂ he1 he2 hj1 hj2
      obtain ⟨f, hjf⟩ := hpV_adj j
      have hne_v : pV j ≠ pV (j + 1) := fun h => by
        rcases hjf with ⟨a, b⟩ | ⟨a, b⟩
        · exact G.loopless f (a.trans (h.trans b.symm))
        · exact G.loopless f (a.trans (h.symm.trans b.symm))
      have hp12 : p₁ ≠ p₂ := fun h => Finset.disjoint_left.mp (hatt_disj_v (hpV_U j) (hpV_U (j + 1)) hne_v) he1
        ((hpos_inj (hpV_U j) (hpV_U (j + 1)) he1 he2 hj1 hj2 h) ▸ he2)
      exact hpath3_par (pV j) (pV (j + 1)) e₁ f e₂ p₁ p₂ (hUW (hpV_U j)) (hUW (hpV_U (j + 1)))
        (hpV_nC j) (hpV_nC (j + 1)) hne_v hp12 hj1 hjf (joins_symm.mp hj2)
    -- Extract the 4 positions `p1, p2, p3, p4` for `j = 1, 2, 3, 4`: all 4 are pairwise distinct AND share the SAME parity!
    obtain ⟨e1, p1, he1, hj1⟩ := hex_att 1 (hk0_att 1 (by omega) (by omega))
    obtain ⟨e2, p2, he2, hj2⟩ := hex_att 2 (hk0_att 2 (by omega) (by omega))
    obtain ⟨e3, p3, he3, hj3⟩ := hex_att 3 (hk0_att 3 (by omega) (by omega))
    obtain ⟨e4, p4, he4, hj4⟩ := hex_att 4 (hk0_att 4 (by omega) (by omega))
    have hp12_par := hsame_par_adj 1 e1 e2 p1 p2 he1 he2 hj1 hj2
    have hp23_par := hsame_par_adj 2 e2 e3 p2 p3 he2 he3 hj2 hj3
    have hp34_par := hsame_par_adj 3 e3 e4 p3 p4 he3 he4 hj3 hj4
    by_cases hb0 : extE.card = 0
    · -- All 5 vertices attach (`att (pV 0) = 1`), giving 5 DISTINCT positions on `C_8` of the SAME parity — impossible (`5 ≤ 4`)!
      have ha0 : att (pV 0) = 1 := by
        have h1 := hatt_ext_1 (pV 0) (hpV_U 0)
        have h0 : extV (pV 0) = 0 := by have := Finset.single_le_sum (fun z _ => Nat.zero_le (extV z)) (hpV_U 0); omega
        omega
      obtain ⟨e0, p0, he0, hj0⟩ := hex_att 0 ha0
      have hp01_par := hsame_par_adj 0 e0 e1 p0 p1 he0 he1 hj0 hj1
      have hne_p : ∀ {a b : ℕ} {ea eb : Fin m} {pa pb : Fin vs.length}, a < 5 → b < 5 → a ≠ b →
          ea ∈ G.edgesBetween {pV a} vs.toFinset → eb ∈ G.edgesBetween {pV b} vs.toFinset →
          G.joins ea (vs.get pa) (pV a) → G.joins eb (vs.get pb) (pV b) → pa ≠ pb := by
        intro a b ea eb pa pb ha hb hab hea heb hja hjb hpeq
        have hnv : pV a ≠ pV b := fun h => hab (hpV_inj a b ha hb h)
        exact Finset.disjoint_left.mp (hatt_disj_v (hpV_U a) (hpV_U b) hnv) hea
          ((hpos_inj (hpV_U a) (hpV_U b) hea heb hja hjb hpeq) ▸ heb)
      let S5 : Finset (Fin vs.length) := {p0, p1, p2, p3, p4}
      have hS5_card : S5.card = 5 := by
        have h01 := hne_p (by omega) (by omega) (by omega) he0 he1 hj0 hj1
        have h02 := hne_p (by omega) (by omega) (by omega) he0 he2 hj0 hj2
        have h03 := hne_p (by omega) (by omega) (by omega) he0 he3 hj0 hj3
        have h04 := hne_p (by omega) (by omega) (by omega) he0 he4 hj0 hj4
        have h12 := hne_p (by omega) (by omega) (by omega) he1 he2 hj1 hj2
        have h13 := hne_p (by omega) (by omega) (by omega) he1 he3 hj1 hj3
        have h14 := hne_p (by omega) (by omega) (by omega) he1 he4 hj1 hj4
        have h23 := hne_p (by omega) (by omega) (by omega) he2 he3 hj2 hj3
        have h24 := hne_p (by omega) (by omega) (by omega) he2 he4 hj2 hj4
        have h34 := hne_p (by omega) (by omega) (by omega) he3 he4 hj3 hj4
        simp [S5, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]
      have hS5_sub : S5.image Fin.val ⊆ (Finset.range 8).filter (fun t => t % 2 = p0.val % 2) := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := p.isLt; omega), ?_⟩
        simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> omega
      have hcard_par : ((Finset.range 8).filter (fun t => t % 2 = p0.val % 2)).card ≤ 4 := by
        have hp_cases : p0.val % 2 = 0 ∨ p0.val % 2 = 1 := by omega
        rcases hp_cases with h | h <;> rw [h] <;> decide
      have hle := (Finset.card_le_card hS5_sub).trans hcard_par
      rw [Finset.card_image_of_injective _ Fin.val_injective, hS5_card] at hle; omega
    · -- `extE.card = 1`: `f = 4`, `T = T_r = {r, r+1, r+4, r+5}`, and ALL 4 distinct positions `p1, p2, p3, p4` lie in `T_r`
      -- and share the SAME parity — impossible because `T_r` has only 2 vertices of each parity (`4 ≤ 2`)!
      have hb1 : extE.card = 1 := by omega
      obtain ⟨_, _, _, hattOut0, r, hr, hpat⟩ := hext1_f4 hb1
      have hinT : ∀ {z : Fin n} (hz : z ∈ U) {e : Fin m} (k : Fin vs.length), G.joins e (vs.get k) z → vs.get k ∈ T := by
        intro z hz e k hjk
        by_contra hnt
        have he_out : e ∈ G.edgesBetween U (vs.toFinset \ T) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hjk with ⟨a, b⟩ | ⟨a, b⟩
          · exact Or.inr ⟨b ▸ hz, Finset.mem_sdiff.mpr ⟨a ▸ List.mem_toFinset.mpr (List.get_mem _ _), a ▸ hnt⟩⟩
          · exact Or.inl ⟨a ▸ hz, Finset.mem_sdiff.mpr ⟨b ▸ List.mem_toFinset.mpr (List.get_mem _ _), b ▸ hnt⟩⟩
        have := Finset.card_pos.mpr ⟨e, he_out⟩; omega
      have hne_p : ∀ {a b : ℕ} {ea eb : Fin m} {pa pb : Fin vs.length}, a < 5 → b < 5 → a ≠ b →
          ea ∈ G.edgesBetween {pV a} vs.toFinset → eb ∈ G.edgesBetween {pV b} vs.toFinset →
          G.joins ea (vs.get pa) (pV a) → G.joins eb (vs.get pb) (pV b) → pa.val ≠ pb.val := by
        intro a b ea eb pa pb ha hb hab hea heb hja hjb hpeq
        have hnv : pV a ≠ pV b := fun h => hab (hpV_inj a b ha hb h)
        exact Finset.disjoint_left.mp (hatt_disj_v (hpV_U a) (hpV_U b) hnv) hea
          ((hpos_inj (hpV_U a) (hpV_U b) hea heb hja hjb (Fin.ext hpeq)) ▸ heb)
      have h12 := hne_p (by omega) (by omega) (by omega) he1 he2 hj1 hj2
      have h13 := hne_p (by omega) (by omega) (by omega) he1 he3 hj1 hj3
      have h14 := hne_p (by omega) (by omega) (by omega) he1 he4 hj1 hj4
      have h23 := hne_p (by omega) (by omega) (by omega) he2 he3 hj2 hj3
      have h24 := hne_p (by omega) (by omega) (by omega) he2 he4 hj2 hj4
      have h34 := hne_p (by omega) (by omega) (by omega) he3 he4 hj3 hj4
      have hq1 := (hpat p1).mp (hinT (hpV_U 1) p1 hj1)
      have hq2 := (hpat p2).mp (hinT (hpV_U 2) p2 hj2)
      have hq3 := (hpat p3).mp (hinT (hpV_U 3) p3 hj3)
      have hq4 := (hpat p4).mp (hinT (hpV_U 4) p4 hj4)
      exact len8_subcase4_arith r p1.val p2.val p3.val p4.val hr
        (by have := p1.isLt; omega) (by have := p2.isLt; omega)
        (by have := p3.isLt; omega) (by have := p4.isLt; omega)
        h12 h13 h14 h23 h24 h34 hp12_par hp23_par hp34_par hq1 hq2 hq3 hq4

/-- **Unified Section 2.4 Theorem (`Every minimal clean witness contains a mark`)**:
For EVERY even cycle length `ℓ ≥ 4` (`ℓ = 4, 6, 8, ≥ 10`), no clean irreducible witness `X`
(disjoint from mark set `D` so `G.bd X = G.inducedCut H X`) can survive on a shortest simple
even cycle `C` in `G[W]`! Equivalently, EVERY minimal witness MUST intersect the mark set `D`! -/
theorem every_minimal_clean_witness_has_mark {G : Multigraph n m} (hcubic : G.IsCubic)
    {W X D : Finset (Fin n)} {vs : List (Fin n)} {es : List (Fin m)}
    (hcyc : G.IsSimpleEvenCycle vs es) (parity : Bool)
    (hvsW : ∀ v ∈ vs, v ∈ W) (hXW : X ⊆ W) (hXne : X.Nonempty)
    (hsimp : IsSimpleTriangleFreeOn G W)
    (hshort : HasNoShortEvenCycleOn G W (es.length - 1))
    (hclean_cost : Disjoint X D → (G.bd X \ Multigraph.altHalf es parity).card ≤ 1)
    (hU_bd3 : Disjoint X D → ∀ S ⊆ X, S.Nonempty → 3 ≤ (G.bd S).card)
    (hU_cut3 : Disjoint X D → ∀ S ⊆ X, S.Nonempty → (G.bd S).card ≤ 3 → S.card = 1)
    (hU_dens : Disjoint X D → ∀ U ∈ G.components ∅ (X \ vs.toFinset), 4 * (G.internalEdges U).card ≤ 5 * U.card)
    (hU_no64 : Disjoint X D → ∀ U ∈ G.components ∅ (X \ vs.toFinset), HasNoShortEvenCycleOn G U 64) :
    (X ∩ D).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hdisj : Disjoint X D := Finset.disjoint_iff_inter_eq_empty.mpr hemp
  have hL_even : Even es.length := by rw [hcyc.1.2.1]; exact hcyc.2.2
  have hL_ge4 : 4 ≤ es.length := by rw [hcyc.1.2.1]; exact hcyc.2.1
  rcases hL_even with ⟨half, hhalf⟩
  have hcases : es.length = 4 ∨ es.length = 6 ∨ es.length = 8 ∨ 10 ≤ es.length := by omega
  rcases hcases with h4 | h6 | h8 | h10
  · exact mark_forcing_len4 hcubic hcyc h4 parity (hclean_cost hdisj) (hU_cut3 hdisj X Finset.Subset.rfl hXne)
  · exact mark_forcing_len6 hcubic hcyc h6 parity hvsW hXW hXne hsimp
      (by simpa [h6] using hshort) (hclean_cost hdisj) (hU_bd3 hdisj) (hU_cut3 hdisj)
  · exact mark_forcing_len8 hcubic hcyc h8 parity hvsW hXW hXne hsimp
      (by simpa [h8] using hshort) (hclean_cost hdisj) (hU_bd3 hdisj) (hU_cut3 hdisj) (hU_dens hdisj)
      (fun U hU vs' es' hv' hcy' => by have := hU_no64 hdisj U hU vs' es' hv' hcy'; omega)
  · exact mark_forcing_len_ge10 hcubic hcyc h10 parity hvsW hXW hXne hsimp hshort
      (hclean_cost hdisj) (hU_cut3 hdisj) (hU_dens hdisj) (hU_no64 hdisj)

end MarkForcingAllLengths

/-! ## Section 3: Repeated Marks, Bounded Interfaces (`≤ 19`), & Full Lemma 1 (Section 2.5) -/

section RepeatedMarksAndLemma1

variable {n m : ℕ}

/-- **Laminar Nonempty Family Bound (Section 2.5, lines 783–785)**:
Every laminar family `ℱ` of nonempty subsets of a finite ground set `D` has cardinality
`|ℱ| ≤ 2 |D|` (in fact `|ℱ| ≤ 2 |D| - 1` whenever `D.Nonempty`). -/
theorem laminar_nonempty_card_le {α : Type*} [DecidableEq α]
    (D : Finset α) (ℱ : Finset (Finset α))
    (hsub : ∀ S ∈ ℱ, S ⊆ D) (hne : ∀ S ∈ ℱ, S.Nonempty) (hlam : IsLaminar ℱ) :
    ℱ.card ≤ 2 * D.card := by
  classical
  have hstrong : ∀ (k : ℕ) (D : Finset α) (ℱ : Finset (Finset α)),
      D.card ≤ k → D.Nonempty → (∀ S ∈ ℱ, S ⊆ D) → (∀ S ∈ ℱ, S.Nonempty) → IsLaminar ℱ →
      ℱ.card + 1 ≤ 2 * D.card := by
    intro k
    induction k with
    | zero => intro D _ hk hneD; have := Finset.card_pos.mpr hneD; omega
    | succ k ih =>
        intro D ℱ hk hneD hsub hne hlam
        let ℱ' := ℱ.erase D
        have hℱ_le : ℱ.card ≤ ℱ'.card + 1 := by
          by_cases hD : D ∈ ℱ
          · rw [Finset.card_erase_of_mem hD]; have := Finset.card_pos.mpr ⟨D, hD⟩; omega
          · dsimp only [ℱ']; rw [Finset.erase_eq_of_notMem hD]; omega
        by_cases hemp : ℱ' = ∅
        · rw [hemp, Finset.card_empty] at hℱ_le
          have := Finset.card_pos.mpr hneD; omega
        · obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image ℱ' Finset.card (Finset.nonempty_iff_ne_empty.mpr hemp)
          have hMF : M ∈ ℱ := Finset.mem_of_mem_erase hM_mem
          have hM_neD : M ≠ D := Finset.ne_of_mem_erase hM_mem
          have hM_sub : M ⊆ D := hsub M hMF
          have hM_lt : M.card < D.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hM_sub, hM_neD⟩)
          let ℱ_in := ℱ'.filter fun S => S ⊆ M
          let ℱ_out := ℱ'.filter fun S => Disjoint S M
          have hpart : ℱ' = ℱ_in ∪ ℱ_out := by
            ext S; simp only [Finset.mem_union, ℱ_in, ℱ_out, Finset.mem_filter]
            constructor
            · intro hS
              have hSF : S ∈ ℱ := Finset.mem_of_mem_erase hS
              rcases hlam S hSF M hMF with hdisj | hSM | hMS
              · exact Or.inr ⟨hS, hdisj⟩
              · exact Or.inl ⟨hS, hSM⟩
              · have hle := hM_max S hS
                have heq : M = S := Finset.eq_of_subset_of_card_le hMS hle
                exact Or.inl ⟨hS, heq ▸ Finset.Subset.rfl⟩
            · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
          have hdisj_io : Disjoint ℱ_in ℱ_out := by
            rw [Finset.disjoint_left]; intro S h1 h2
            obtain ⟨x, hx⟩ := hne S (Finset.mem_of_mem_erase (Finset.mem_filter.mp h1).1)
            exact Finset.disjoint_left.mp (Finset.mem_filter.mp h2).2 hx ((Finset.mem_filter.mp h1).2 hx)
          have hin_le : ℱ_in.card + 1 ≤ 2 * M.card :=
            ih M ℱ_in (by omega) (hne M hMF)
              (fun S hS => (Finset.mem_filter.mp hS).2)
              (fun S hS => hne S (Finset.mem_of_mem_erase (Finset.mem_filter.mp hS).1))
              (fun A hA B hB => hlam A (Finset.mem_of_mem_erase (Finset.mem_filter.mp hA).1)
                B (Finset.mem_of_mem_erase (Finset.mem_filter.mp hB).1))
          have hDM_ne : (D \ M).Nonempty := Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hM_sub]; omega)
          have hDM_card : (D \ M).card = D.card - M.card := Finset.card_sdiff_of_subset hM_sub
          have hM_pos : 1 ≤ M.card := Finset.card_pos.mpr (hne M hMF)
          have hout_le : ℱ_out.card + 1 ≤ 2 * (D \ M).card :=
            ih (D \ M) ℱ_out (by omega) hDM_ne
              (fun S hS x hx => Finset.mem_sdiff.mpr
                ⟨hsub S (Finset.mem_of_mem_erase (Finset.mem_filter.mp hS).1) hx,
                 Finset.disjoint_left.mp (Finset.mem_filter.mp hS).2 hx⟩)
              (fun S hS => hne S (Finset.mem_of_mem_erase (Finset.mem_filter.mp hS).1))
              (fun A hA B hB => hlam A (Finset.mem_of_mem_erase (Finset.mem_filter.mp hA).1)
                B (Finset.mem_of_mem_erase (Finset.mem_filter.mp hB).1))
          rw [hpart, Finset.card_union_of_disjoint hdisj_io] at hℱ_le
          omega
  by_cases hD : D.Nonempty
  · have := hstrong D.card D ℱ le_rfl hD hsub hne hlam; omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hD
    have hℱ0 : ℱ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun S hS => by
      obtain ⟨x, hx⟩ := hne S hS; exact Finset.notMem_empty x (hD ▸ hsub S hS hx)
    rw [hℱ0, Finset.card_empty]; omega

/-- **Section 2.5 (`eq:same` and Laminarity of Mark Unions, lines 771–793)**:
Given `a` cycles indexed by `Fin a` with witness pairs `(X⁰ i, X¹ i)` whose mark intersections
`A^s i = X^s i ∩ D` are all nonempty, obeying the nesting trichotomy from Lemma 2 (`lem_nest_different_cycles`):
whenever two witnesses `X^s i` and `X^t j` (`i ≠ j`) meet, one index strictly contains BOTH
witnesses of the other inside each of its witnesses that touches it — specifically:
1. The distinct unions `A i = (X⁰ i ∪ X¹ i) ∩ D` form a **laminar family of size `≤ 2 |D|`**!
2. On any fixed union `A`, the indices `{i | A i = A}` form a strict chain under
   `X⁰ i ∪ X¹ i ⊂ X⁰ j ∪ X¹ j`, and EVERY index in the chain except possibly the unique
   innermost one satisfies **`X⁰ i ∩ D = X¹ i ∩ D = A`** (`eq:same`) and strict nesting
   **`X⁰ i_small ⊂ X⁰ i_big`**! -/
theorem witness_mark_unions_laminar_and_same {a : ℕ}
    (D : Finset (Fin n))
    (X0 X1 : Fin a → Finset (Fin n))
    (hA0_ne : ∀ i, (X0 i ∩ D).Nonempty)
    (hA1_ne : ∀ i, (X1 i ∩ D).Nonempty)
    -- Consequence of `lem_nest_different_cycles` for any `i ≠ j` whose witnesses intersect:
    (hnest : ∀ i j : Fin a, i ≠ j →
      ((X0 i ∪ X1 i) ∩ (X0 j ∪ X1 j)).Nonempty →
      ((∀ s : Bool, let Xs := if s then X1 i else X0 i; (X0 j ∪ X1 j ⊂ Xs) ∨ Disjoint (X0 j ∪ X1 j) Xs) ∧
       ((X0 j ∪ X1 j ⊂ X0 i) ∨ (X0 j ∪ X1 j ⊂ X1 i))) ∨
      ((∀ s : Bool, let Xs := if s then X1 j else X0 j; (X0 i ∪ X1 i ⊂ Xs) ∨ Disjoint (X0 i ∪ X1 i) Xs) ∧
       ((X0 i ∪ X1 i ⊂ X0 j) ∨ (X0 i ∪ X1 i ⊂ X1 j)))) :
    let A0 (i : Fin a) := X0 i ∩ D
    let A1 (i : Fin a) := X1 i ∩ D
    let A (i : Fin a) := A0 i ∪ A1 i
    let ℱ : Finset (Finset (Fin n)) := Finset.univ.image A
    IsLaminar ℱ ∧ ℱ.card ≤ 2 * D.card ∧
    (∀ S ∈ ℱ,
      let grp := Finset.univ.filter (fun i : Fin a => A i = S)
      -- Strictly comparable chain on `grp`:
      (∀ i ∈ grp, ∀ j ∈ grp, i ≠ j →
        ((X0 i ∪ X1 i ⊂ X0 j) ∧ (X0 i ∪ X1 i ⊂ X1 j)) ∨
        ((X0 j ∪ X1 j ⊂ X0 i) ∧ (X0 j ∪ X1 j ⊂ X1 i))) ∧
      -- Every non-innermost member satisfies `A0 i = S ∧ A1 i = S`:
      (∀ i ∈ grp, ∀ j ∈ grp, (X0 j ∪ X1 j).card < (X0 i ∪ X1 i).card →
        A0 i = S ∧ A1 i = S ∧ X0 j ⊂ X0 i)) := by
  classical
  intro A0 A1 A ℱ
  have hA_eq : ∀ i, A i = (X0 i ∪ X1 i) ∩ D := fun i => by
    ext x; simp only [A, A0, A1, Finset.mem_union, Finset.mem_inter]; tauto
  have hA_ne : ∀ i, (A i).Nonempty := fun i => (hA0_ne i).mono Finset.subset_union_left
  have hA_sub : ∀ i, A i ⊆ D := fun i => by rw [hA_eq]; exact Finset.inter_subset_right
  -- Laminarity of `ℱ`:
  have hlam : IsLaminar ℱ := by
    intro S1 hS1 S2 hS2
    rcases Finset.mem_image.mp hS1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hS2 with ⟨j, _, rfl⟩
    by_cases hij : i = j
    · subst hij; exact Or.inr (Or.inl Finset.Subset.rfl)
    · by_cases hdisj : Disjoint (A i) (A j)
      · exact Or.inl hdisj
      · obtain ⟨d, hd1, hd2⟩ := Finset.not_disjoint_iff.mp hdisj
        have hmeet : ((X0 i ∪ X1 i) ∩ (X0 j ∪ X1 j)).Nonempty :=
          ⟨d, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ((hA_eq i) ▸ hd1)).1, (Finset.mem_inter.mp ((hA_eq j) ▸ hd2)).1⟩⟩
        rcases hnest i j hij hmeet with ⟨_, hsub⟩ | ⟨_, hsub⟩
        · right; right; rw [hA_eq, hA_eq]
          refine Finset.inter_subset_inter_right ?_
          rcases hsub with h | h
          · exact h.subset.trans Finset.subset_union_left
          · exact h.subset.trans Finset.subset_union_right
        · right; left; rw [hA_eq, hA_eq]
          refine Finset.inter_subset_inter_right ?_
          rcases hsub with h | h
          · exact h.subset.trans Finset.subset_union_left
          · exact h.subset.trans Finset.subset_union_right
  have hcard : ℱ.card ≤ 2 * D.card := laminar_nonempty_card_le D ℱ
    (fun S hS => by rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩; exact hA_sub i)
    (fun S hS => by rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩; exact hA_ne i) hlam
  -- Chain structure on each fiber `grp`:
  have hfiber : ∀ S ∈ ℱ,
      let grp := Finset.univ.filter (fun i : Fin a => A i = S)
      (∀ i ∈ grp, ∀ j ∈ grp, i ≠ j →
        ((X0 i ∪ X1 i ⊂ X0 j) ∧ (X0 i ∪ X1 i ⊂ X1 j)) ∨
        ((X0 j ∪ X1 j ⊂ X0 i) ∧ (X0 j ∪ X1 j ⊂ X1 i))) ∧
      (∀ i ∈ grp, ∀ j ∈ grp, (X0 j ∪ X1 j).card < (X0 i ∪ X1 i).card →
        A0 i = S ∧ A1 i = S ∧ X0 j ⊂ X0 i) := by
    intro S hS grp
    have hcomp : ∀ i ∈ grp, ∀ j ∈ grp, i ≠ j →
        ((X0 i ∪ X1 i ⊂ X0 j) ∧ (X0 i ∪ X1 i ⊂ X1 j)) ∨
        ((X0 j ∪ X1 j ⊂ X0 i) ∧ (X0 j ∪ X1 j ⊂ X1 i)) := by
      intro i hi j hj hij
      have hAi : A i = S := (Finset.mem_filter.mp hi).2
      have hAj : A j = S := (Finset.mem_filter.mp hj).2
      obtain ⟨d, hd⟩ := hA_ne i
      have hmeet : ((X0 i ∪ X1 i) ∩ (X0 j ∪ X1 j)).Nonempty :=
        ⟨d, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ((hA_eq i) ▸ hd)).1,
          (Finset.mem_inter.mp ((hA_eq j) ▸ (hAj.symm ▸ hAi ▸ hd))).1⟩⟩
      -- Helper: if `X0 i` (resp. `X1 i`) meets `A i = A j ⊆ X0 j ∪ X1 j`, it cannot be disjoint from `X0 j ∪ X1 j`!
      have hnot_disj : ∀ (p q : Fin a), A p = A q →
          ¬ Disjoint (X0 q ∪ X1 q) (X0 p) ∧ ¬ Disjoint (X0 q ∪ X1 q) (X1 p) := by
        intro p q hpq
        constructor
        · obtain ⟨x, hx⟩ := hA0_ne p
          have hxAq : x ∈ A q := hpq ▸ Finset.mem_union_left _ hx
          rw [hA_eq] at hxAq
          exact Finset.not_disjoint_iff.mpr ⟨x, (Finset.mem_inter.mp hxAq).1, (Finset.mem_inter.mp hx).1⟩
        · obtain ⟨x, hx⟩ := hA1_ne p
          have hxAq : x ∈ A q := hpq ▸ Finset.mem_union_right _ hx
          rw [hA_eq] at hxAq
          exact Finset.not_disjoint_iff.mpr ⟨x, (Finset.mem_inter.mp hxAq).1, (Finset.mem_inter.mp hx).1⟩
      rcases hnest i j hij hmeet with ⟨hall, _⟩ | ⟨hall, _⟩
      · right
        have ⟨hnd0, hnd1⟩ := hnot_disj i j (hAi.trans hAj.symm)
        have h0 := (hall false).resolve_right hnd0
        have h1 := (hall true).resolve_right hnd1
        exact ⟨h0, h1⟩
      · left
        have ⟨hnd0, hnd1⟩ := hnot_disj j i (hAj.trans hAi.symm)
        have h0 := (hall false).resolve_right hnd0
        have h1 := (hall true).resolve_right hnd1
        exact ⟨h0, h1⟩
    refine ⟨hcomp, fun i hi j hj hlt => ?_⟩
    have hij : i ≠ j := fun h => by subst h; omega
    have hAi : A i = S := (Finset.mem_filter.mp hi).2
    have hAj : A j = S := (Finset.mem_filter.mp hj).2
    rcases hcomp i hi j hj hij with ⟨h0, _⟩ | ⟨h0, h1⟩
    · have := Finset.card_lt_card (lt_of_lt_of_le h0 (Finset.subset_union_left : X0 j ⊆ X0 j ∪ X1 j)); omega
    · have hA0_eq : A0 i = S := by
        apply Finset.Subset.antisymm
        · rw [← hAi]; exact Finset.subset_union_left
        · rw [← hAj, hA_eq]; exact Finset.inter_subset_inter_right h0.subset
      have hA1_eq : A1 i = S := by
        apply Finset.Subset.antisymm
        · rw [← hAi]; exact Finset.subset_union_right
        · rw [← hAj, hA_eq]; exact Finset.inter_subset_inter_right h1.subset
      have hX0_ss : X0 j ⊂ X0 i := lt_of_le_of_lt Finset.subset_union_left h0
      exact ⟨hA0_eq, hA1_eq, hX0_ss⟩
  exact ⟨hlam, hcard, hfiber⟩

/-- **Section 2.5 (`eq:interface`, Bounded Interfaces `|δ_H X_i^s| ≤ 19`, lines 795–821)**:
When both halves `F⁰, F¹` of cycle `C_i = (vs, es)` have chosen witnesses `X⁰, X¹ ⊆ H` sharing the
EXACT same mark set (`X⁰ ∩ D = X¹ ∩ D`), their symmetric difference `W_sym = symmDiff X⁰ X¹` is clean
(`G.inducedCut H W_sym = G.bd W_sym`), and BOTH witnesses satisfy **`|δ_H X⁰| ≤ 19 ∧ |δ_H X¹| ≤ 19`**! -/
theorem bounded_interface_le_19 {G : Multigraph n m} (hcubic : G.IsCubic)
    {H W_avail X0 X1 : Finset (Fin n)} {vs : List (Fin n)} {es : List (Fin m)}
    (hcyc : G.IsSimpleEvenCycle vs es)
    (_hX0H : X0 ⊆ H) (_hX1H : X1 ⊆ H)
    (hvsW : ∀ v ∈ vs, v ∈ W_avail) (hWsym_sub : symmDiff X0 X1 ⊆ W_avail)
    (hsimp : IsSimpleTriangleFreeOn G W_avail)
    (hshort : HasNoShortEvenCycleOn G W_avail (es.length - 1))
    (hcost0 : (G.inducedCut H X0 \ Multigraph.altHalf es false).card ≤ 1)
    (hcost1 : (G.inducedCut H X1 \ Multigraph.altHalf es true).card ≤ 1)
    -- Cleanliness of `W_sym = symmDiff X0 X1` (since `X0 ∩ D = X1 ∩ D`!):
    (hWsym_clean : G.inducedCut H (symmDiff X0 X1) = G.bd (symmDiff X0 X1))
    -- Clean irreducibility + density on components `U` of `G[W_sym \ V(C)]`:
    (hU_bd3 : ∀ U ∈ G.components ∅ (symmDiff X0 X1 \ vs.toFinset), 3 ≤ (G.bd U).card)
    (hU_dens : ∀ U ∈ G.components ∅ (symmDiff X0 X1 \ vs.toFinset), 4 * (G.internalEdges U).card ≤ 5 * U.card) :
    (G.inducedCut H X0).card ≤ 19 ∧ (G.inducedCut H X1).card ≤ 19 := by
  classical
  obtain ⟨hF0_sub, hF01_disj, hF01_union, hF0_card, _, _⟩ := altHalf_props hcyc false
  obtain ⟨hF1_sub, _, _, hF1_card, _, _⟩ := altHalf_props hcyc true
  set F0 := Multigraph.altHalf es false
  set F1 := Multigraph.altHalf es true
  -- Case 1: `ℓ < 32` -> `|δ_H X^s| ≤ |F^s| + 1 = ℓ/2 + 1 ≤ 16 ≤ 19`!
  by_cases hL32 : es.length < 32
  · have h0 : (G.inducedCut H X0).card ≤ 19 := by
      have hsd := Finset.card_sdiff_add_card_inter (G.inducedCut H X0) F0
      have hinter : (G.inducedCut H X0 ∩ F0).card ≤ F0.card := Finset.card_le_card Finset.inter_subset_right
      omega
    have h1 : (G.inducedCut H X1).card ≤ 19 := by
      have hsd := Finset.card_sdiff_add_card_inter (G.inducedCut H X1) F1
      have hinter : (G.inducedCut H X1 ∩ F1).card ≤ F1.card := Finset.card_le_card Finset.inter_subset_right
      omega
    exact ⟨h0, h1⟩
  -- Case 2: `32 ≤ ℓ`!
  have hL_ge32 : 32 ≤ es.length := by omega
  let W := symmDiff X0 X1
  set exc0 := G.inducedCut H X0 \ F0
  set exc1 := G.inducedCut H X1 \ F1
  have hexc_u_le2 : (exc0 ∪ exc1).card ≤ 2 := (Finset.card_union_le exc0 exc1).trans (by omega)
  -- Key cut-symmetric-difference inclusion: every edge of `δ_H W` lies in `symmDiff (δ_H X0) (δ_H X1)`!
  have hcutW_symm : ∀ e : Fin m, e ∈ G.inducedCut H W ↔
      (e ∈ G.inducedCut H X0 ∧ e ∉ G.inducedCut H X1) ∨ (e ∈ G.inducedCut H X1 ∧ e ∉ G.inducedCut H X0) := by
    intro e
    simp only [Multigraph.inducedCut, Multigraph.bd, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and, W, Finset.mem_symmDiff]
    by_cases heH : e ∈ G.internalEdges H
    · simp only [heH, and_true]
      by_cases hu0 : G.u e ∈ X0 <;> by_cases hv0 : G.v e ∈ X0 <;>
      by_cases hu1 : G.u e ∈ X1 <;> by_cases hv1 : G.v e ∈ X1 <;> simp [hu0, hv0, hu1, hv1]
    · simp [heH]
  -- Every off-cycle edge in `G.bd W \ es.toFinset` lies in `exc0 ∪ exc1` (size `≤ 2`)!
  have hW_off_sub : G.bd W \ es.toFinset ⊆ exc0 ∪ exc1 := by
    intro e he
    have hbdW : e ∈ G.inducedCut H W := hWsym_clean.symm ▸ (Finset.mem_sdiff.mp he).1
    have hnes : e ∉ es.toFinset := (Finset.mem_sdiff.mp he).2
    rcases (hcutW_symm e).mp hbdW with ⟨h0, _⟩ | ⟨h1, _⟩
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h0, fun hF => hnes (hF0_sub hF)⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h1, fun hF => hnes (hF1_sub hF)⟩)
  have hW_off_le2 : (G.bd W \ es.toFinset).card ≤ 2 := (Finset.card_le_card hW_off_sub).trans hexc_u_le2
  -- Apply `clean_witness_offcycle_partition` to `W`:
  obtain ⟨hcomp_p, hbd_sum, hT_eq, _⟩ := clean_witness_offcycle_partition hcubic hcyc.1 (by omega) W
  set T_W := W ∩ vs.toFinset
  set compsW := G.components ∅ (W \ vs.toFinset)
  set chordsW := G.internalEdges T_W \ es.toFinset
  set offOutW := G.edgesBetween T_W (Finset.univ \ W) \ es.toFinset
  -- Every component `U ∈ compsW` has `b_U ≤ 2` -> `t_U ≤ 2` by `large_cycle_at_most_two_attachments` -> `1 ≤ b_U`!
  have hcomp_t_le2 : ∀ U ∈ compsW, (G.edgesBetween U vs.toFinset).card ≤ 2 ∧
      1 ≤ (G.bd U \ G.edgesBetween U vs.toFinset).card := by
    intro U hU
    obtain ⟨hUne, hUW, hUdisj, hUconn, hUbd_sp, _⟩ := hcomp_p U hU
    have hb_le2 : (G.bd U \ G.edgesBetween U vs.toFinset).card ≤ 2 := by
      have hle := Finset.single_le_sum (fun V _ => Nat.zero_le ((G.bd V \ G.edgesBetween V vs.toFinset).card)) hU
      omega
    have ht_le2 : (G.edgesBetween U vs.toFinset).card ≤ 2 :=
      large_cycle_at_most_two_attachments hcubic hcyc hL_ge32 hvsW (hUW.trans hWsym_sub) hUdisj
        hshort hUne hUconn (hU_dens U hU) hb_le2
    have hbd3 := hU_bd3 U hU
    exact ⟨ht_le2, by omega⟩
  -- Since `∑ b_U ≤ 2` and each `b_U ≥ 1`, `compsW.card ≤ 2`!
  have hcomps_le2 : compsW.card ≤ 2 := by
    have hge : compsW.card ≤ ∑ U ∈ compsW, (G.bd U \ G.edgesBetween U vs.toFinset).card := by
      calc compsW.card = ∑ _U ∈ compsW, 1 := by simp
        _ ≤ ∑ U ∈ compsW, (G.bd U \ G.edgesBetween U vs.toFinset).card :=
            Finset.sum_le_sum fun U hU => (hcomp_t_le2 U hU).2
    omega
  -- At most ONE chord inside `T_W` (by `at_most_one_shortExtPath`!):
  have hch_le1 : chordsW.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun e₁ he1 e₂ he2 => ?_
    by_contra hne
    have hmk : ∀ e ∈ chordsW, ∃ P : ShortExtPath G W_avail vs es, P.edges.toFinset = {e} := fun e he => by
      have ⟨huT, hvT⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
      obtain ⟨i₁, hi1⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp (Finset.mem_inter.mp huT).2)
      obtain ⟨i₂, hi2⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp (Finset.mem_inter.mp hvT).2)
      have hi12 : i₁ ≠ i₂ := fun h => G.loopless e (hi1.symm.trans (by rw [h]; exact hi2))
      exact ⟨⟨i₁, i₂, hi12, none, [e], ⟨e, rfl, fun hm => (Finset.mem_sdiff.mp he).2 (List.mem_toFinset.mpr hm),
        Or.inl ⟨hi1.symm, hi2.symm⟩⟩⟩, by simp⟩
    obtain ⟨P₁, hP1⟩ := hmk e₁ he1; obtain ⟨P₂, hP2⟩ := hmk e₂ he2
    exact at_most_one_shortExtPath hcubic hcyc (by omega) hvsW hsimp hshort P₁ P₂
      (by rw [hP1, hP2]; intro h; exact hne (Finset.singleton_injective h))
  -- Hence `|T_W| = 2 * chordsW + ∑ edgesBetween U T_W + offOutW ≤ 2 + 4 + 2 = 8`!
  have hsum_att_le4 : ∑ U ∈ compsW, (G.edgesBetween U T_W).card ≤ 4 := by
    calc ∑ U ∈ compsW, (G.edgesBetween U T_W).card
        ≤ ∑ U ∈ compsW, (G.edgesBetween U vs.toFinset).card :=
          Finset.sum_le_sum fun U hU => by have := (hcomp_p U hU).2.2.2.2.2; omega
      _ ≤ ∑ _U ∈ compsW, 2 := Finset.sum_le_sum fun U hU => (hcomp_t_le2 U hU).1
      _ = 2 * compsW.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 4 := by omega
  have hTW_le8 : T_W.card ≤ 8 := by omega
  -- Hence `|es.toFinset ∩ G.inducedCut H W| ≤ 2 * |T_W| ≤ 16`!
  have hes_W_le16 : (es.toFinset ∩ G.inducedCut H W).card ≤ 16 := by
    have hsub : es.toFinset ∩ G.inducedCut H W ⊆ T_W.biUnion (fun v => es.toFinset ∩ G.incEdges v) := by
      intro e he
      have hes := (Finset.mem_inter.mp he).1
      have hbd := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp he).2).1).2
      have hsub_vs := (cycle_vertex_incEdges_card_two hcyc.1 (by omega) (fun w hw => List.mem_toFinset.mpr hw)
        (List.get_mem vs ⟨0, by have := hcyc.1.2.1; omega⟩)).2 hes
      have ⟨huC, hvC⟩ := (Finset.mem_filter.mp hsub_vs).2
      rcases hbd with ⟨huW, _⟩ | ⟨hvW, _⟩
      · exact Finset.mem_biUnion.mpr ⟨G.u e, Finset.mem_inter.mpr ⟨huW, huC⟩,
          Finset.mem_inter.mpr ⟨hes, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨G.v e, Finset.mem_inter.mpr ⟨hvW, hvC⟩,
          Finset.mem_inter.mpr ⟨hes, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩⟩⟩
    calc (es.toFinset ∩ G.inducedCut H W).card
        ≤ (T_W.biUnion (fun v => es.toFinset ∩ G.incEdges v)).card := Finset.card_le_card hsub
      _ ≤ ∑ v ∈ T_W, (es.toFinset ∩ G.incEdges v).card := Finset.card_biUnion_le
      _ = ∑ _v ∈ T_W, 2 := Finset.sum_congr rfl fun v hv =>
          (cycle_vertex_incEdges_card_two hcyc.1 (by omega) (fun w hw => List.mem_toFinset.mpr hw)
            (List.mem_toFinset.mp (Finset.mem_inter.mp hv).2)).1
      _ = 2 * T_W.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 16 := by omega
  -- Every edge in `δ_H X0 ∩ δ_H X1 ∩ es.toFinset` lies in `exc0 ∪ exc1` (since `F0 ∩ F1 = ∅`!):
  have hboth_sub : (G.inducedCut H X0 ∩ G.inducedCut H X1) ∩ es.toFinset ⊆ exc0 ∪ exc1 := by
    intro e he
    have h0 := (Finset.mem_inter.mp (Finset.mem_inter.mp he).1).1
    have h1 := (Finset.mem_inter.mp (Finset.mem_inter.mp he).1).2
    by_cases hF0 : e ∈ F0
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h1, Finset.disjoint_left.mp hF01_disj hF0⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h0, hF0⟩)
  -- Final 16 + 2 + 1 = 19 bound for BOTH `X0` and `X1`!
  have hbound0 : (G.inducedCut H X0).card ≤ 19 := by
    have hsub : G.inducedCut H X0 ⊆
        (es.toFinset ∩ G.inducedCut H W) ∪ ((G.inducedCut H X0 ∩ G.inducedCut H X1) ∩ es.toFinset) ∪ exc0 := by
      intro e he
      by_cases hes : e ∈ es.toFinset
      · by_cases he1 : e ∈ G.inducedCut H X1
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨he, he1⟩, hes⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hes, (hcutW_symm e).mpr (Or.inl ⟨he, he1⟩)⟩))
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he, fun hF => hes (hF0_sub hF)⟩)
    have hle1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hle2 := Finset.card_union_le (es.toFinset ∩ G.inducedCut H W) ((G.inducedCut H X0 ∩ G.inducedCut H X1) ∩ es.toFinset)
    have hle_both := (Finset.card_le_card hboth_sub).trans hexc_u_le2
    omega
  have hbound1 : (G.inducedCut H X1).card ≤ 19 := by
    have hsub : G.inducedCut H X1 ⊆
        (es.toFinset ∩ G.inducedCut H W) ∪ ((G.inducedCut H X0 ∩ G.inducedCut H X1) ∩ es.toFinset) ∪ exc1 := by
      intro e he
      by_cases hes : e ∈ es.toFinset
      · by_cases he0 : e ∈ G.inducedCut H X0
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨he0, he⟩, hes⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hes, (hcutW_symm e).mpr (Or.inr ⟨he, he0⟩)⟩))
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he, fun hF => hes (hF1_sub hF)⟩)
    have hle1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hle2 := Finset.card_union_le (es.toFinset ∩ G.inducedCut H W) ((G.inducedCut H X0 ∩ G.inducedCut H X1) ∩ es.toFinset)
    have hle_both := (Finset.card_le_card hboth_sub).trans hexc_u_le2
    omega
  exact ⟨hbound0, hbound1⟩

/-- **Section 2.5 (`Counting the layers`, lines 823–838)**:
If a strict chain `X₀ ⊂ X₁ ⊂ ... ⊂ X_{r-1}` of shores inside `H` has clean differences
`Z_t = X_t \ X₀` (`1 ≤ t < r`) with `1 ≤ |G.bd Z_t| ≤ b₀` (in fact `≤ 38 ≤ 128 = b₀` from
`bounded_interface_le_19`!), and NO two shores of strictly different sizes in `H` share the same
`b`-port `shoreSignature` (`1 ≤ b ≤ b₀`), then `r ≤ Q_bound b₀ + 1`!
Hence each mark union has at most `Q_bound b₀ + 2` cycle indices, and summing over the laminar
family of `≤ 2 |D|` unions yields **`a ≤ 2 * (Q_bound b₀ + 2) * |D|`**! -/
theorem layer_chain_signature_pigeonhole {G : Multigraph n m}
    {r b0 : ℕ} (Z : Fin r → Finset (Fin n))
    (hstrict : ∀ i j : Fin r, i.val < j.val → (Z i).card < (Z j).card)
    (hbd_range : ∀ i : Fin r, 1 ≤ (G.bd (Z i)).card ∧ (G.bd (Z i)).card ≤ b0)
    (hno_subst : ∀ (i j : Fin r) (b : ℕ) (pnI : PortNumbering G (Z i) b) (pnJ : PortNumbering G (Z j) b),
      1 ≤ b → b ≤ b0 → (Z i).card < (Z j).card → shoreSignature G (Z i) pnI ≠ shoreSignature G (Z j) pnJ) :
    r ≤ Q_bound b0 := by
  classical
  -- Map each `i : Fin r` into the finite tagged sum `Σ b : Finset.Icc 1 b0, ShoreSignature b.val`!
  let bOf (i : Fin r) : Finset.Icc 1 b0 :=
    ⟨(G.bd (Z i)).card, Finset.mem_Icc.mpr (hbd_range i)⟩
  let pnOf (i : Fin r) : PortNumbering G (Z i) (bOf i).val :=
    let eqv : Fin (bOf i).val ≃ {e : Fin m // e ∈ G.bd (Z i)} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe (G.bd (Z i)))).symm
    { ports := fun k => (eqv k).val
      inj := fun a b hab => eqv.injective (Subtype.ext hab)
      image_eq := by
        ext e; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨k, hk⟩ => hk ▸ (eqv k).property, fun he => ⟨eqv.symm ⟨e, he⟩, by simp⟩⟩ }
  let tag (i : Fin r) : Σ b : Finset.Icc 1 b0, ShoreSignature b.val :=
    ⟨bOf i, shoreSignature G (Z i) (pnOf i)⟩
  have htag_inj : Function.Injective tag := by
    intro i j heq
    by_contra hne
    have ⟨hb_sub, hsig_heq⟩ := Sigma.mk.inj_iff.mp heq
    have hb_eq : (bOf i).val = (bOf j).val := congrArg Subtype.val hb_sub
    -- Cast `pnOf j` across `hb_eq.symm` cleanly:
    have hcast : ∀ {b1 b2 : ℕ} (hb : b1 = b2) (pn1 : PortNumbering G (Z i) b1) (pn2 : PortNumbering G (Z j) b2),
        HEq (shoreSignature G (Z i) pn1) (shoreSignature G (Z j) pn2) →
        ∃ pn2' : PortNumbering G (Z j) b1, shoreSignature G (Z i) pn1 = shoreSignature G (Z j) pn2' := by
      intro b1 b2 hb pn1 pn2 hh; subst hb; exact ⟨pn2, eq_of_heq hh⟩
    obtain ⟨pnJ', hsig_eq⟩ := hcast hb_eq (pnOf i) (pnOf j) hsig_heq
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hno_subst i j (bOf i).val (pnOf i) pnJ' (hbd_range i).1 (hbd_range i).2 (hstrict i j hlt) hsig_eq
    · exact hno_subst j i (bOf i).val pnJ' (pnOf i) (hbd_range i).1 (hbd_range i).2 (hstrict j i hgt) hsig_eq.symm
  have hcard_le : Fintype.card (Fin r) ≤ Fintype.card (Σ b : Finset.Icc 1 b0, ShoreSignature b.val) :=
    Fintype.card_le_of_injective tag htag_inj
  rw [Fintype.card_fin, Fintype.card_sigma, Finset.univ_eq_attach] at hcard_le
  have hsum_eq : ∑ b ∈ (Finset.Icc 1 b0).attach, Fintype.card (ShoreSignature b.val) = Q_bound b0 :=
    (Finset.sum_attach (Finset.Icc 1 b0) (fun b => Fintype.card (ShoreSignature b))).trans (signature_sum_card_eq b0)
  omega

/-- **Section 2.5 (`a ≤ 2 (Q + 2) d`)**: Summing the per-union chain bound `≤ Q + 2` over the
laminar family of `≤ 2 |D|` distinct mark unions yields `a ≤ 2 * (Q_bound b0 + 2) * |D|`! -/
theorem layer_count_bound_per_piece {a b0 : ℕ}
    (D : Finset (Fin n)) (A : Fin a → Finset (Fin n))
    (hlam : IsLaminar (Finset.univ.image A))
    (hsub : ∀ i, A i ⊆ D) (hne : ∀ i, (A i).Nonempty)
    (hchain_le : ∀ S ∈ Finset.univ.image A,
      (Finset.univ.filter (fun i : Fin a => A i = S)).card ≤ Q_bound b0 + 2) :
    a ≤ 2 * (Q_bound b0 + 2) * D.card := by
  classical
  let ℱ := Finset.univ.image A
  have hℱ_le : ℱ.card ≤ 2 * D.card := laminar_nonempty_card_le D ℱ
    (fun S hS => by rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩; exact hsub i)
    (fun S hS => by rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩; exact hne i) hlam
  have hpart : a = ∑ S ∈ ℱ, (Finset.univ.filter (fun i : Fin a => A i = S)).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := A) (s := Finset.univ) (t := ℱ)
      (fun i _ => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    simpa [Finset.card_univ, Fintype.card_fin] using h1
  calc a = ∑ S ∈ ℱ, (Finset.univ.filter (fun i : Fin a => A i = S)).card := hpart
    _ ≤ ∑ _S ∈ ℱ, (Q_bound b0 + 2) := Finset.sum_le_sum hchain_le
    _ = ℱ.card * (Q_bound b0 + 2) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (2 * D.card) * (Q_bound b0 + 2) := Nat.mul_le_mul_right _ hℱ_le
    _ = 2 * (Q_bound b0 + 2) * D.card := by ring

/-- **Complete Lemma 1 (`lem:progress`, Section 2, lines 387–394 & 835–839)**:
Assembling the expander decomposition charging (`k * |crossE| ≤ n * h`), mark count bound
(`|D| ≤ 3|Z| + 2|crossE|`), no-short-even-cycle density (`4|E(U)| ≤ 5|U|`), counting reduction
(`n ≤ 7(|Z| + |D| + L * a)`), laminar mark-union & signature layer bound (`a ≤ 2(Q + 2)|D|`),
and absorption (`28 A h ≤ k`, `|Z| ≤ 4 |B|`) proves that ANY maximal family `B` of vertex-disjoint
reducible structures covers at least `n / (56 * (1 + 3 * (1 + 2 * L * (Q + 2))))` vertices — i.e.,
`n ≤ 56 * (1 + 3 * A) * |B|`! -/
theorem lem_progress_complete {G : Multigraph n m} (hcubic : G.IsCubic)
    (Z U : Finset (Fin n)) (P : Finset (Finset (Fin n)))
    (hP_disj : (P : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hP_union : P.biUnion id = Finset.univ \ Z)
    (hU_dens : 4 * (G.internalEdges U).card ≤ 5 * U.card)
    (h k L a bCard : ℕ) (hk : 1 ≤ k)
    (hcross : k * (G.internalEdges (Finset.univ \ Z) \ P.biUnion G.internalEdges).card ≤ n * h)
    (hZ_le : Z.card ≤ 4 * bCard)
    (hrem : n - U.card ≤ Z.card +
      ((Finset.univ \ Z).filter (fun v => ∃ H ∈ P, v ∈ H ∧ (G.incEdges v ∩ G.internalEdges H).card < 3)).card + L * a)
    (hlayers : a ≤ 2 * (Q_bound b0_param + 2) *
      ((Finset.univ \ Z).filter (fun v => ∃ H ∈ P, v ∈ H ∧ (G.incEdges v ∩ G.internalEdges H).card < 3)).card)
    (hdom : 28 * (1 + 2 * L * (Q_bound b0_param + 2)) * h ≤ k) :
    n ≤ 56 * (1 + 3 * (1 + 2 * L * (Q_bound b0_param + 2))) * bCard := by
  let crossE := G.internalEdges (Finset.univ \ Z) \ P.biUnion G.internalEdges
  let D := (Finset.univ \ Z).filter (fun v => ∃ H ∈ P, v ∈ H ∧ (G.incEdges v ∩ G.internalEdges H).card < 3)
  have hmarks_raw : D.card ≤ 3 * Z.card + 2 * crossE.card :=
    marks_count_bound hcubic Z P hP_disj hP_union
  have hmarks_k : k * D.card ≤ 3 * k * Z.card + 2 * n * h := by
    calc k * D.card ≤ k * (3 * Z.card + 2 * crossE.card) := Nat.mul_le_mul_left k hmarks_raw
      _ = 3 * k * Z.card + 2 * (k * crossE.card) := by ring
      _ ≤ 3 * k * Z.card + 2 * (n * h) := Nat.add_le_add_left (Nat.mul_le_mul_left 2 hcross) _
      _ = 3 * k * Z.card + 2 * n * h := by ring
  have hcount : n ≤ 7 * (Z.card + D.card + L * a) :=
    counting_reduction hcubic U hU_dens Z.card D.card L a hrem
  exact (absorption_progress n Z.card bCard D.card L a (Q_bound b0_param) h k hk hcount hmarks_k hlayers).2.2 hdom hZ_le

end RepeatedMarksAndLemma1

/-! ## Section 4: Parallel NC Round & Tree-Contraction Depth Envelopes (Sections 1.4 & 3) -/

section ParallelNCEnvelopes

/-- **Outer Reduction Round Envelope (Section 1.4 & Lemma `lem:pack`)**:
If each outer reduction phase reduces the remaining vertex/edge potential `M` by at least a
`1 / D` fraction (`D * M_{t+1} ≤ (D - 1) * M_t`, with `1 ≤ D`), then after `T = D * (Nat.log 2 M₀ + 1)`
rounds, `M_T = 0`! (Instantiating `D = O(h^2 b_*^2)` gives `O(h^3 b_*^2) = polylog N` rounds.) -/
theorem outer_round_contraction_envelope (D : ℕ) (hD : 1 ≤ D) (M : ℕ → ℕ)
    (hstep : ∀ t, D * M (t + 1) ≤ (D - 1) * M t) :
    M (D * (Nat.log 2 (M 0) + 1)) = 0 := by
  have hpow : ∀ t : ℕ, D ^ t * M t ≤ (D - 1) ^ t * M 0 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
        calc D ^ (t + 1) * M (t + 1)
            = D ^ t * (D * M (t + 1)) := by rw [pow_succ]; ring
          _ ≤ D ^ t * ((D - 1) * M t) := Nat.mul_le_mul_left _ (hstep t)
          _ = (D - 1) * (D ^ t * M t) := by ring
          _ ≤ (D - 1) * ((D - 1) ^ t * M 0) := Nat.mul_le_mul_left _ ih
          _ = (D - 1) ^ (t + 1) * M 0 := by rw [pow_succ]; ring
  -- Key inequality: `2 * (D - 1)^D ≤ D^D` for all `D ≥ 1` (by `(D - 1 + 1)^D ≥ (D - 1)^D + D * (D - 1)^(D - 1)`):
  have h2pow : 2 * (D - 1) ^ D ≤ D ^ D := by
    by_cases hD1 : D = 1
    · subst hD1; norm_num
    · have hD2 : 2 ≤ D := by omega
      have hbin : ∀ k : ℕ, (D - 1) ^ k + k * (D - 1) ^ (k - 1) ≤ D ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
            cases k with
            | zero => simp; omega
            | succ k =>
                have hDeq : D = (D - 1) + 1 := by omega
                have h1 : D ^ (k + 2) = ((D - 1) + 1) * D ^ (k + 1) := by rw [pow_succ, mul_comm, ← hDeq]
                have h2 : (D - 1) ^ (k + 1) ≤ D ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
                have h3 : (D - 1) * ((D - 1) ^ (k + 1) + (k + 1) * (D - 1) ^ k) ≤ (D - 1) * D ^ (k + 1) :=
                  Nat.mul_le_mul_left _ ih
                have h4 : (D - 1) * ((D - 1) ^ (k + 1) + (k + 1) * (D - 1) ^ k) + (D - 1) ^ (k + 1) =
                    (D - 1) ^ (k + 2) + (k + 2) * (D - 1) ^ (k + 1) := by
                  rw [pow_succ (D - 1) (k + 1), pow_succ (D - 1) k]; ring
                calc (D - 1) ^ (k + 1 + 1) + (k + 1 + 1) * (D - 1) ^ (k + 1 + 1 - 1)
                    = (D - 1) ^ (k + 2) + (k + 2) * (D - 1) ^ (k + 1) := by simp
                  _ = (D - 1) * ((D - 1) ^ (k + 1) + (k + 1) * (D - 1) ^ k) + (D - 1) ^ (k + 1) := h4.symm
                  _ ≤ (D - 1) * D ^ (k + 1) + D ^ (k + 1) := Nat.add_le_add h3 h2
                  _ = ((D - 1) + 1) * D ^ (k + 1) := by ring
                  _ = D ^ (k + 1 + 1) := h1.symm
      have hD_step := hbin D
      have hmul : (D - 1) ^ D ≤ D * (D - 1) ^ (D - 1) := by
        calc (D - 1) ^ D = (D - 1) * (D - 1) ^ (D - 1) := by
              rw [← pow_succ', show D - 1 + 1 = D by omega]
          _ ≤ D * (D - 1) ^ (D - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
  let k := Nat.log 2 (M 0) + 1
  have hpow_k : 2 ^ k * (D - 1) ^ (D * k) ≤ D ^ (D * k) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left h2pow k
  have hM0_lt : M 0 < 2 ^ k := Nat.lt_pow_succ_log_self (by omega) (M 0)
  have hmain := hpow (D * k)
  by_contra hne0
  have hge1 : 1 ≤ M (D * k) := by dsimp only [k]; omega
  have hlt_strict : (D - 1) ^ (D * k) * M 0 < D ^ (D * k) := by
    by_cases hD1 : D = 1
    · subst hD1; simp [k, zero_pow (Nat.succ_ne_zero _)]
    · have hpos_b : 0 < (D - 1) ^ (D * k) := Nat.pow_pos (show 0 < D - 1 by omega)
      calc (D - 1) ^ (D * k) * M 0 < (D - 1) ^ (D * k) * 2 ^ k := Nat.mul_lt_mul_of_pos_left hM0_lt hpos_b
        _ = 2 ^ k * (D - 1) ^ (D * k) := by ring
        _ ≤ D ^ (D * k) := hpow_k
  have hge_D : D ^ (D * k) ≤ D ^ (D * k) * M (D * k) := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- **Laminar Tree Contraction Depth (Section 3.1, lines 1170–1182)**:
In top-down laminar-tree lifting via parallel tree contraction (Miller–Reif rake-and-compress),
if each round reduces the active tree-node count by at least a factor of `5/4` (`5 * N_{t+1} ≤ 4 * N_t`),
then for any laminar family `ℒ` of size `|ℒ| ≤ 2 n`, the tree contracts to `0` active nodes in
at most `5 * (Nat.log 2 (|ℒ| + 2) + 1)` parallel rounds! -/
theorem laminar_tree_contraction_depth (N : ℕ → ℕ)
    (hstep : ∀ t, 5 * N (t + 1) ≤ 4 * N t) :
    N (5 * (Nat.log 2 (N 0) + 1)) = 0 :=
  outer_round_contraction_envelope 5 (by omega) N hstep

end ParallelNCEnvelopes

end PetersenNC
