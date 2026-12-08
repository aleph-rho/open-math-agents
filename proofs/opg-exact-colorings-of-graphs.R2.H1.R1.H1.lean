import OMAReductions.R_opg_exact_colorings_of_graphs_R2_H1_R1

open scoped Sym2
open Finset
open OMA.S_opg_exact_colorings_of_graphs
open OMA.R_opg_exact_colorings_of_graphs_R2
open OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1

namespace OMA.P_opg_exact_colorings_of_graphs_R2_H1_R1_H1

def edgeColors {a r : ℕ} (eA : Sym2 (Fin a) → Option (Fin r))
    (S : Finset (Fin a)) : Finset (Fin r) :=
  (((S ×ˢ S).filter fun p => p.1 ≠ p.2).image fun p => eA s(p.1, p.2)).eraseNone

lemma mem_edgeColors {a r : ℕ} (eA : Sym2 (Fin a) → Option (Fin r))
    (S : Finset (Fin a)) (z : Fin r) :
    z ∈ edgeColors eA S ↔ ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ eA s(x, y) = some z := by
  simp only [edgeColors, mem_eraseNone, mem_image, mem_filter, mem_product, Prod.exists]
  aesop

lemma edgeColors_empty {a r : ℕ} (eA : Sym2 (Fin a) → Option (Fin r)) :
    edgeColors eA ∅ = ∅ := by
  simp [edgeColors]

theorem avoid_of_graph {a b r s c m : ℕ} {mB : Bool}
    (hn : a + b ≤ 2 * c)
    (hc : c = 1 + (a + 1) * b + r + s + mB.toNat)
    (eA : Sym2 (Fin a) → Option (Fin r))
    (nA : Fin a → Option (Fin s))
    (heA : edgeColors eA univ = univ)
    (hnA : (univ.image nA).eraseNone = univ)
    (hmB : mB = true → 2 ≤ b)
    (ok : ∀ (S : Finset (Fin a)) (T : Finset (Fin b)),
      1 + (S.card + 1) * T.card + (edgeColors eA S).card +
        (S.image nA).eraseNone.card + (if mB = true ∧ 2 ≤ T.card then 1 else 0) ≠ m) :
    ¬ P c m := by
  classical
  apply avoid_iff_finite.mpr
  let edge : Option (Fin a ⊕ Fin b) → Option (Fin a ⊕ Fin b) →
      Option ((Option (Fin a) × Fin b) ⊕ (Fin r ⊕ (Fin s ⊕ Fin mB.toNat)))
    | none, some (.inr y) | some (.inr y), none => some (.inl (none, y))
    | some (.inl x), some (.inr y) | some (.inr y), some (.inl x) => some (.inl (some x, y))
    | some (.inl x), some (.inl x') => (eA s(x, x')).map fun z => .inr (.inl z)
    | none, some (.inl x) | some (.inl x), none => (nA x).map fun w => .inr (.inr (.inl w))
    | some (.inr y), some (.inr y') =>
      if h : y ≠ y' ∧ mB = true then some (.inr (.inr (.inr ⟨0, by simp [h.2]⟩))) else none
    | none, none => none
  have sym (i j) : edge i j = edge j i := by
    rcases i with _ | (x | y) <;> rcases j with _ | (x' | y')
    all_goals try rfl
    · simp only [edge, Sym2.eq_swap]
    · simp only [edge, ne_comm]
  have hcard :
      Fintype.card (Option ((Option (Fin a) × Fin b) ⊕ (Fin r ⊕ (Fin s ⊕ Fin mB.toNat)))) = c := by
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  apply transfer (V := Fin a ⊕ Fin b) (by simpa using hn) hcard edge sym
  let pal := fun U : Finset (Option (Fin a ⊕ Fin b)) =>
    insert (edge none none) (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => edge p.1 p.2)
  let S := fun U : Finset (Option (Fin a ⊕ Fin b)) =>
    univ.filter fun x : Fin a => some (.inl x) ∈ U
  let T := fun U : Finset (Option (Fin a ⊕ Fin b)) =>
    univ.filter fun y : Fin b => some (.inr y) ∈ U
  let B := fun U : Finset (Option (Fin a ⊕ Fin b)) =>
    if h : mB = true ∧ 2 ≤ (T U).card then ({⟨0, by simp [h.1]⟩} : Finset (Fin mB.toNat)) else ∅
  let G := fun U : Finset (Option (Fin a ⊕ Fin b)) =>
    (((S U).insertNone ×ˢ T U).disjSum
      ((edgeColors eA (S U)).disjSum
        (((S U).image nA).eraseNone.disjSum (B U)))).insertNone
  have colors (U : Finset (Option (Fin a ⊕ Fin b))) (hU : none ∈ U) : pal U = G U := by
    ext k
    change k ∈ insert _ _ ↔ k ∈ G U
    rw [pal_mem edge]
    constructor
    · rintro (rfl | ⟨u, hu, v, hv, hne, rfl⟩)
      · exact none_mem_insertNone
      · have hS (x : Fin a) (hx : some (.inl x : Fin a ⊕ Fin b) ∈ U) : x ∈ S U := by
          simpa [S] using hx
        have hT (y : Fin b) (hy : some (.inr y : Fin a ⊕ Fin b) ∈ U) : y ∈ T U := by
          simpa [T] using hy
        have hNA (x : Fin a) (hx : some (.inl x : Fin a ⊕ Fin b) ∈ U) :
            ((nA x).map fun w => Sum.inr (Sum.inr (Sum.inl w))) ∈ G U := by
          cases h : nA x with
          | none => exact none_mem_insertNone
          | some w =>
            simp only [Option.map_some, G, some_mem_insertNone, inr_mem_disjSum, inl_mem_disjSum,
              mem_eraseNone, mem_image]
            exact ⟨x, hS x hx, h⟩
        rcases u with _ | (x | y) <;> rcases v with _ | (x' | y')
        · exact (hne rfl).elim
        · exact hNA x' hv
        · simp [edge, G, hT y' hv]
        · exact hNA x hu
        · cases h : eA s(x, x') with
          | none =>
            simp only [edge, h, Option.map_none]
            exact none_mem_insertNone
          | some z =>
            have hxx : x ≠ x' := fun e => hne (by rw [e])
            simp only [edge, h, Option.map_some, G, some_mem_insertNone, inr_mem_disjSum,
              inl_mem_disjSum, mem_edgeColors]
            exact ⟨x, hS x hu, x', hS x' hv, hxx, h⟩
        · simp [edge, G, hS x hu, hT y' hv]
        · simp [edge, G, hT y hu]
        · simp [edge, G, hS x' hv, hT y hu]
        · by_cases h : y ≠ y' ∧ mB = true
          · have h2 : 2 ≤ (T U).card := Finset.one_lt_card.mpr ⟨y, hT y hu, y', hT y' hv, h.1⟩
            simp [edge, h, G, B, h2]
          · simp only [edge, dif_neg h]
            exact none_mem_insertNone
    · intro hk
      rcases k with _ | (⟨ox, y⟩ | (z | (w | q)))
      · exact Or.inl rfl
      · rcases ox with _ | x
        · have hy : some (.inr y : Fin a ⊕ Fin b) ∈ U := by simpa [G, T] using hk
          exact Or.inr ⟨none, hU, some (.inr y), hy, by simp, rfl⟩
        · have hxy : some (.inl x : Fin a ⊕ Fin b) ∈ U ∧ some (.inr y : Fin a ⊕ Fin b) ∈ U := by
            simpa [G, S, T] using hk
          exact Or.inr ⟨some (.inl x), hxy.1, some (.inr y), hxy.2, by simp, rfl⟩
      · simp only [G, some_mem_insertNone, inr_mem_disjSum, inl_mem_disjSum, mem_edgeColors,
          S, mem_filter, mem_univ, true_and] at hk
        obtain ⟨x, hx, x', hx', hxx, he⟩ := hk
        exact Or.inr ⟨some (.inl x), hx, some (.inl x'), hx', by simp [hxx], by simp [edge, he]⟩
      · simp only [G, some_mem_insertNone, inr_mem_disjSum, inl_mem_disjSum, mem_eraseNone,
          mem_image, S, mem_filter, mem_univ, true_and] at hk
        obtain ⟨x, hx, hn'⟩ := hk
        exact Or.inr ⟨none, hU, some (.inl x), hx, by simp, by simp [edge, hn']⟩
      · simp only [G, some_mem_insertNone, inr_mem_disjSum] at hk
        by_cases h : mB = true ∧ 2 ≤ (T U).card
        · obtain ⟨y, hy, y', hy', hyy⟩ := Finset.one_lt_card.mp (show 1 < (T U).card by omega)
          have hq : q = ⟨0, by simp [h.1]⟩ := by simpa [B, h] using hk
          have hyU : some (.inr y : Fin a ⊕ Fin b) ∈ U := by simpa [T] using hy
          have hy'U : some (.inr y' : Fin a ⊕ Fin b) ∈ U := by simpa [T] using hy'
          exact Or.inr ⟨some (.inr y), hyU, some (.inr y'), hy'U, by simp [hyy],
            by simp [edge, hyy, h.1, hq]⟩
        · simp [B, h] at hk
  change pal univ = univ ∧ ∀ U, none ∈ U → (pal U).card ≠ m
  constructor
  · rw [colors _ (mem_univ _)]
    have hSu : S univ = univ := by simp [S]
    have hTu : T univ = univ := by simp [T]
    have hBu : B univ = univ := by
      ext q
      have hmb : mB = true := by
        cases h : mB
        · have := q.isLt; simp [h] at this
        · rfl
      have h2 : 2 ≤ (T univ).card := by simpa [hTu] using hmB hmb
      simp only [B, hmb, h2, and_self, ↓reduceDIte, mem_singleton, mem_univ, iff_true]
      exact Fin.ext (by have := q.isLt; simp [hmb] at this; omega)
    have hIu : (univ : Finset (Fin a)).insertNone = univ := by
      ext v; cases v <;> simp
    ext k
    rcases k with _ | (⟨ox, y⟩ | (z | (w | q)))
    · simp [G]
    · simp [G, hSu, hTu, hIu]
    · simp [G, hSu, heA]
    · simp [G, hSu, hnA]
    · simp [G, hBu]
  · intro U hU
    rw [colors U hU]
    have hB : (B U).card = if mB = true ∧ 2 ≤ (T U).card then 1 else 0 := by
      dsimp only [B]; split_ifs <;> simp
    have hG : (G U).card = 1 + ((S U).card + 1) * (T U).card + (edgeColors eA (S U)).card +
        ((S U).image nA).eraseNone.card + (if mB = true ∧ 2 ≤ (T U).card then 1 else 0) := by
      simp only [G, card_insertNone, card_disjSum, card_product, hB]
      omega
    rw [hG]
    exact ok (S U) (T U)

def nAOpt (a : ℕ) (use : Bool) : Fin a → Option (Fin use.toNat) :=
  match use with
  | false => fun _ => none
  | true => fun _ => some ⟨0, by decide⟩

lemma nAOpt_univ {a : ℕ} (use : Bool) (h : use = true → 0 < a) :
    (univ.image (nAOpt a use)).eraseNone = univ := by
  cases use with
  | false => ext z; exact Fin.elim0 z
  | true =>
    ext z
    simp only [mem_eraseNone, mem_image, mem_univ, true_and, iff_true, nAOpt]
    exact ⟨⟨0, h rfl⟩, congrArg some (Fin.ext (by dsimp only; have hz : z.val < 1 := z.isLt; omega))⟩

lemma nAOpt_card {a : ℕ} (use : Bool) (S : Finset (Fin a)) :
    (S.image (nAOpt a use)).eraseNone.card = if use = true ∧ 1 ≤ S.card then 1 else 0 := by
  cases use with
  | false =>
    have : (S.image (nAOpt a false)).eraseNone = ∅ := by
      ext z; exact Fin.elim0 z
    simp [this]
  | true =>
    by_cases hS : S.Nonempty
    · have h1 : 1 ≤ S.card := Nat.succ_le_of_lt hS.card_pos
      have heq : (S.image (nAOpt a true)).eraseNone = {⟨0, by decide⟩} := by
        ext z
        simp only [mem_eraseNone, mem_image, mem_singleton, nAOpt]
        constructor
        · intro _; exact Fin.ext (by dsimp only; have hz : z.val < 1 := z.isLt; omega)
        · intro hz; obtain ⟨x, hx⟩ := hS; exact ⟨x, hx, congrArg some hz.symm⟩
      simp [heq, h1]
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS; simp

def eAEmpty (a : ℕ) : Sym2 (Fin a) → Option (Fin 0) := fun _ => none

lemma eAEmpty_univ (a : ℕ) : edgeColors (eAEmpty a) univ = univ := by
  ext z; exact Fin.elim0 z

lemma eAEmpty_card {a : ℕ} (S : Finset (Fin a)) : (edgeColors (eAEmpty a) S).card = 0 := by
  have : edgeColors (eAEmpty a) S = ∅ := by ext z; exact Fin.elim0 z
  simp [this]

def eAClique (a : ℕ) : Sym2 (Fin a) → Option (Fin 1) :=
  fun e => if e.IsDiag then none else some 0

lemma eAClique_univ {a : ℕ} (ha : 2 ≤ a) : edgeColors (eAClique a) univ = univ := by
  ext z
  simp only [mem_edgeColors, mem_univ, true_and, iff_true, eAClique]
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], ?_⟩
  have hnd : ¬ (s(⟨0, by omega⟩, ⟨1, by omega⟩) : Sym2 (Fin a)).IsDiag := by
    simp [Sym2.mk_isDiag_iff, Fin.ext_iff]
  simp [hnd, Subsingleton.elim _ z]

lemma eAClique_card {a : ℕ} (S : Finset (Fin a)) :
    (edgeColors (eAClique a) S).card = if 2 ≤ S.card then 1 else 0 := by
  by_cases h2 : 2 ≤ S.card
  · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
    have heq : edgeColors (eAClique a) S = {0} := by
      ext z
      simp only [mem_edgeColors, mem_singleton, eAClique]
      constructor
      · intro _; exact Subsingleton.elim _ _
      · intro hz
        subst hz
        exact ⟨x, hx, y, hy, hxy, by simp [Sym2.mk_isDiag_iff, hxy]⟩
    simp [heq, h2]
  · have heq : edgeColors (eAClique a) S = ∅ := by
      ext z
      simp only [mem_edgeColors, notMem_empty, iff_false, not_exists, not_and]
      intro x hx y hy hxy
      have := Finset.card_le_one.mp (show S.card ≤ 1 by omega) x hx y hy
      exact (hxy this).elim
    simp [heq, h2]

def eAStar (a r : ℕ) : Sym2 (Fin a) → Option (Fin r) :=
  Sym2.lift ⟨fun x y =>
    if hx : x.val = 0 ∧ 1 ≤ y.val ∧ y.val ≤ r then some ⟨y.val - 1, by omega⟩
    else if hy : y.val = 0 ∧ 1 ≤ x.val ∧ x.val ≤ r then some ⟨x.val - 1, by omega⟩
    else none,
    fun x y => by dsimp only; split_ifs <;> first | rfl | omega⟩

lemma eAStar_univ {a r : ℕ} (h : r + 1 ≤ a) : edgeColors (eAStar a r) univ = univ := by
  ext z
  simp only [mem_edgeColors, mem_univ, true_and, iff_true]
  refine ⟨⟨0, by omega⟩, ⟨z.val + 1, by omega⟩, by simp [Fin.ext_iff], ?_⟩
  simp [eAStar]

lemma eAStar_card_le {a r : ℕ} (h : r + 1 ≤ a) (S : Finset (Fin a)) :
    (edgeColors (eAStar a r) S).card ≤ S.card - 1 := by
  let zero : Fin a := ⟨0, by omega⟩
  by_cases h0 : zero ∈ S
  · let g : Fin r → Fin a := fun z => ⟨z.val + 1, by omega⟩
    have hg : Function.Injective g := fun u v e => Fin.ext (by
      have := congrArg Fin.val e; dsimp only [g] at this; omega)
    rw [← Finset.card_image_of_injective (edgeColors (eAStar a r) S) hg]
    calc ((edgeColors (eAStar a r) S).image g).card
        ≤ (S.erase zero).card := by
          apply card_le_card
          intro v hv
          obtain ⟨z, hz, rfl⟩ := mem_image.mp hv
          obtain ⟨x, hx, y, hy, _, hxy⟩ := (mem_edgeColors _ _ _).mp hz
          simp only [eAStar, Sym2.lift_mk] at hxy
          have hgz : g z ∈ S := by
            split_ifs at hxy with h1 h2
            · have hv' : y.val - 1 = z.val := congrArg Fin.val (Option.some.inj hxy)
              have : g z = y := Fin.ext (by dsimp only [g]; omega)
              rwa [this]
            · have hv' : x.val - 1 = z.val := congrArg Fin.val (Option.some.inj hxy)
              have : g z = x := Fin.ext (by dsimp only [g]; omega)
              rwa [this]
          exact mem_erase.mpr ⟨by simp [g, zero, Fin.ext_iff], hgz⟩
      _ = S.card - 1 := card_erase_of_mem h0
  · have heq : edgeColors (eAStar a r) S = ∅ := by
      ext z
      simp only [mem_edgeColors, notMem_empty, iff_false, not_exists, not_and]
      intro x hx y hy _ hxy
      have hx0 : x.val ≠ 0 := fun e => h0 ((show x = zero from Fin.ext e) ▸ hx)
      have hy0 : y.val ≠ 0 := fun e => h0 ((show y = zero from Fin.ext e) ▸ hy)
      simp [eAStar, hx0, hy0] at hxy
    simp [heq]

def cycNext (a : ℕ) (ha : 3 ≤ a) (x : Fin a) : Fin a :=
  if h : x.val + 1 < a then ⟨x.val + 1, h⟩ else ⟨0, by omega⟩

lemma cycNext_val {a : ℕ} (ha : 3 ≤ a) (x : Fin a) :
    (cycNext a ha x).val = (x.val + 1) % a := by
  unfold cycNext
  split_ifs with h
  · exact (Nat.mod_eq_of_lt h).symm
  · have : x.val + 1 = a := by omega
    simp [this]

lemma cycNext_ne {a : ℕ} (ha : 3 ≤ a) (x : Fin a) : cycNext a ha x ≠ x := by
  intro e
  have hv := congrArg Fin.val e
  rw [cycNext_val ha] at hv
  by_cases h : x.val + 1 < a
  · rw [Nat.mod_eq_of_lt h] at hv; omega
  · have : x.val + 1 = a := by omega
    rw [this, Nat.mod_self] at hv; omega

lemma cycNext_next_ne {a : ℕ} (ha : 3 ≤ a) (x : Fin a) :
    cycNext a ha (cycNext a ha x) ≠ x := by
  intro e
  have hv := congrArg Fin.val e
  rw [cycNext_val ha, cycNext_val ha] at hv
  by_cases h1 : x.val + 1 < a
  · rw [Nat.mod_eq_of_lt h1] at hv
    by_cases h2 : x.val + 2 < a
    · rw [Nat.mod_eq_of_lt (by omega : x.val + 1 + 1 < a)] at hv; omega
    · have : x.val + 1 + 1 = a := by omega
      rw [this, Nat.mod_self] at hv; omega
  · have h1' : x.val + 1 = a := by omega
    rw [h1', Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega

def eACycle (a : ℕ) (ha : 3 ≤ a) : Sym2 (Fin a) → Option (Fin a) :=
  Sym2.lift ⟨fun x y =>
    if y = cycNext a ha x then some x
    else if x = cycNext a ha y then some y
    else none,
    fun x y => by
      dsimp only
      by_cases h1 : y = cycNext a ha x
      · have h2 : x ≠ cycNext a ha y := by
          intro e; exact cycNext_next_ne ha x (by rw [← h1, ← e])
        rw [if_pos h1, if_neg h2, if_pos h1]
      · by_cases h2 : x = cycNext a ha y
        · rw [if_neg h1, if_pos h2, if_pos h2]
        · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1]⟩

lemma eACycle_univ {a : ℕ} (ha : 3 ≤ a) : edgeColors (eACycle a ha) univ = univ := by
  ext z
  simp only [mem_edgeColors, mem_univ, true_and, iff_true]
  exact ⟨z, cycNext a ha z, (cycNext_ne ha z).symm, by simp [eACycle]⟩

lemma eACycle_card_le {a : ℕ} (ha : 3 ≤ a) (S : Finset (Fin a))
    (hS1 : 1 ≤ S.card) (hSa : S.card < a) :
    (edgeColors (eACycle a ha) S).card ≤ S.card - 1 := by
  have hmem : ∀ z ∈ edgeColors (eACycle a ha) S, z ∈ S ∧ cycNext a ha z ∈ S := by
    intro z hz
    obtain ⟨x, hx, y, hy, _, hxy⟩ := (mem_edgeColors _ _ _).mp hz
    simp only [eACycle, Sym2.lift_mk] at hxy
    split_ifs at hxy with h1 h2
    · obtain rfl := Option.some.inj hxy
      exact ⟨hx, h1 ▸ hy⟩
    · obtain rfl := Option.some.inj hxy
      exact ⟨hy, h2 ▸ hx⟩
  have hsub : edgeColors (eACycle a ha) S ⊆ S := fun z hz => (hmem z hz).1
  have hne : edgeColors (eACycle a ha) S ≠ S := by
    intro heq
    have hstep : ∀ z ∈ S, cycNext a ha z ∈ S := fun z hz => (hmem z (heq.symm ▸ hz)).2
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have hwalk : ∀ t : ℕ, (⟨(x₀.val + t) % a, Nat.mod_lt _ (by omega)⟩ : Fin a) ∈ S := by
      intro t
      induction t with
      | zero =>
        have : (⟨(x₀.val + 0) % a, Nat.mod_lt _ (by omega)⟩ : Fin a) = x₀ :=
          Fin.ext (by simp [Nat.mod_eq_of_lt x₀.isLt])
        rwa [this]
      | succ t ih =>
        have hnxt := hstep _ ih
        have hval : cycNext a ha ⟨(x₀.val + t) % a, Nat.mod_lt _ (by omega)⟩ =
            ⟨(x₀.val + (t + 1)) % a, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext
          rw [cycNext_val ha]
          simp only [Nat.mod_add_mod, Nat.add_assoc]
        rwa [hval] at hnxt
    have hall : S = univ := by
      ext y
      simp only [mem_univ, iff_true]
      have hw := hwalk (a - x₀.val + y.val)
      have heq' : (⟨(x₀.val + (a - x₀.val + y.val)) % a, Nat.mod_lt _ (by omega)⟩ : Fin a) = y := by
        apply Fin.ext
        dsimp only
        have hadd : x₀.val + (a - x₀.val + y.val) = a + y.val := by omega
        rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt y.isLt]
      rwa [heq'] at hw
    rw [hall, card_univ, Fintype.card_fin] at hSa
    omega
  have hlt : (edgeColors (eACycle a ha) S).card < S.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  omega

lemma hk_double {m₀ k : ℕ} (hm0 : 6 ≤ m₀) (hkmin : ∀ d, 2 ≤ d → d < k → d ∣ m₀)
    (hk5 : 5 ≤ k) : 2 * k ≤ m₀ := by
  have hd1 : (k - 2) ∣ m₀ := hkmin (k - 2) (by omega) (by omega)
  have hd2 : (k - 1) ∣ m₀ := hkmin (k - 1) (by omega) (by omega)
  have hcop : Nat.Coprime (k - 2) (k - 1) := by
    have : k - 1 = (k - 2) + 1 := by omega
    rw [this]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hmul : (k - 2) * (k - 1) ≤ m₀ :=
    Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd hd1 hd2)
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 2 := ⟨k - 2, by omega⟩
  have h1 : t + 2 - 2 = t := by omega
  have h2 : t + 2 - 1 = t + 1 := by omega
  rw [h1, h2] at hmul
  nlinarith

lemma star_cycle_core {m₀ k a b r : ℕ} {add_nA add_mB : Bool}
    (hm0 : 6 ≤ m₀) (hk3 : 3 ≤ k) (hkndvd : ¬ k ∣ m₀)
    (hkmin : ∀ d, 2 ≤ d → d < k → d ∣ m₀)
    (ha : a = k - 1) (hb2 : 2 ≤ b) (hsum : 1 + k * b + r = 2 * m₀) (hr : r ≤ a)
    (eA : Sym2 (Fin a) → Option (Fin r))
    (heA_univ : edgeColors eA univ = univ)
    (heA_lt : ∀ S : Finset (Fin a), 1 ≤ S.card → S.card < a → (edgeColors eA S).card ≤ S.card - 1)
    (hcompat : add_mB = true → add_nA = true) :
    ¬ P (2 * m₀ + add_nA.toNat + add_mB.toNat) (m₀ + add_nA.toNat + add_mB.toNat) := by
  have hkm : k ≤ m₀ := by
    by_cases h5 : 5 ≤ k
    · have := hk_double hm0 hkmin h5; omega
    · omega
  have h3b : 3 * b ≤ 2 * m₀ := by
    have := Nat.mul_le_mul_right b hk3
    omega
  have ha1 : a + 1 = k := by omega
  apply avoid_of_graph (a := a) (b := b) (r := r) (s := add_nA.toNat) (mB := add_mB)
    (by omega) (by rw [ha1]; omega) eA (nAOpt a add_nA) heA_univ
    (nAOpt_univ add_nA (fun _ => by omega)) (fun _ => hb2)
  intro S T heq
  rw [nAOpt_card] at heq
  set i := S.card
  set j := T.card
  set e := (edgeColors eA S).card
  have hi : i ≤ a := by simpa [i] using S.card_le_univ
  have hj : j ≤ b := by simpa [j] using T.card_le_univ
  have he_le : e ≤ r := by simpa [e] using (edgeColors eA S).card_le_univ
  by_cases hi0 : i = 0
  · have hSe : S = ∅ := Finset.card_eq_zero.mp hi0
    have he0 : e = 0 := by simp [e, hSe, edgeColors_empty]
    have hna0 : (if add_nA = true ∧ 1 ≤ i then 1 else 0) = 0 := if_neg (by omega)
    have hmb_le : (if add_mB = true ∧ 2 ≤ j then 1 else 0) ≤ add_mB.toNat := by
      cases add_mB with
      | false => simp
      | true => split_ifs <;> simp
    rw [hna0, hi0, he0] at heq
    omega
  · have hi1 : 1 ≤ i := by omega
    by_cases hmb : add_mB = true ∧ j ≤ 1
    · have hna : add_nA = true := hcompat hmb.1
      have hmb_eq : (if add_mB = true ∧ 2 ≤ j then 1 else 0) = 0 := if_neg (by omega)
      have hna_eq : (if add_nA = true ∧ 1 ≤ i then 1 else 0) = 1 := if_pos ⟨hna, hi1⟩
      rw [hmb_eq, hna_eq, hna, hmb.1] at heq
      simp only [Bool.toNat_true] at heq
      have hcore : (i + 1) * j + e = m₀ := by omega
      by_cases hj0 : j = 0
      · rw [hj0, Nat.mul_zero, Nat.zero_add] at hcore
        omega
      · have hj1 : j = 1 := by omega
        rw [hj1, Nat.mul_one] at hcore
        by_cases hk5 : 5 ≤ k
        · have := hk_double hm0 hkmin hk5; omega
        · by_cases hk4 : k = 4
          · have h2d : 2 ∣ m₀ := hkmin 2 (by omega) (by omega)
            have h3d : 3 ∣ m₀ := hkmin 3 (by omega) (by omega)
            have h6d : 6 ∣ m₀ :=
              (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2d h3d
            by_cases hm12 : 12 ≤ m₀
            · omega
            · obtain ⟨t, ht⟩ := h6d
              have hm6 : m₀ = 6 := by omega
              rw [hk4] at hsum
              have hr3 : r = 3 := by omega
              by_cases hia : i < a
              · have := heA_lt S hi1 hia; omega
              · have hSu : S = univ := Finset.eq_univ_of_card S (by simp; omega)
                have her : e = r := by simp [e, hSu, heA_univ]
                omega
          · omega
    · have hmb_eq : (if add_mB = true ∧ 2 ≤ j then 1 else 0) = add_mB.toNat := by
        cases add_mB with
        | false => simp
        | true =>
          have hj2 : 2 ≤ j := by simp only [true_and] at hmb; omega
          simp [hj2]
      have hna_eq : (if add_nA = true ∧ 1 ≤ i then 1 else 0) = add_nA.toNat := by
        cases add_nA <;> simp [hi1]
      rw [hmb_eq, hna_eq] at heq
      have hcore : 1 + (i + 1) * j + e = m₀ := by omega
      by_cases hia : i < a
      · have hd : (i + 1) ∣ m₀ := hkmin (i + 1) (by omega) (by omega)
        have he_i : e ≤ i - 1 := heA_lt S hi1 hia
        have hde : (i + 1) ∣ (1 + e) := by
          have : m₀ = (i + 1) * j + (1 + e) := by omega
          rw [this] at hd
          exact (Nat.dvd_add_right ⟨j, rfl⟩).mp hd
        have hle := Nat.le_of_dvd (by omega) hde
        omega
      · have hSu : S = univ := Finset.eq_univ_of_card S (by simp; omega)
        have her : e = r := by simp [e, hSu, heA_univ]
        have hia' : i + 1 = k := by omega
        rw [hia', her] at hcore
        exact hkndvd ⟨b - j, by rw [Nat.mul_sub]; omega⟩

lemma star_cycle_avoid (m₀ : ℕ) (hm0 : 6 ≤ m₀) (heven : m₀ % 2 = 0)
    (add_nA add_mB : Bool) (hcompat : add_mB = true → add_nA = true) :
    ¬ P (2 * m₀ + add_nA.toNat + add_mB.toNat) (m₀ + add_nA.toNat + add_mB.toNat) := by
  classical
  have hex : ∃ d, 2 ≤ d ∧ ¬ d ∣ m₀ :=
    ⟨m₀ + 1, by omega, fun h => by have := Nat.le_of_dvd (by omega) h; omega⟩
  let k := Nat.find hex
  have hk_spec : 2 ≤ k ∧ ¬ k ∣ m₀ := Nat.find_spec hex
  have hkmin : ∀ d, 2 ≤ d → d < k → d ∣ m₀ := fun d hd hlt =>
    not_not.mp fun hnd => Nat.find_min hex hlt ⟨hd, hnd⟩
  have hk3 : 3 ≤ k := by
    by_contra hlt
    have hk2 : k = 2 := by omega
    exact hk_spec.2 ⟨m₀ / 2, by rw [hk2]; omega⟩
  have hkm : k ≤ m₀ := by
    by_cases h5 : 5 ≤ k
    · have := hk_double hm0 hkmin h5; omega
    · omega
  let a := k - 1
  let q := (2 * m₀) / k
  let r₀ := (2 * m₀) % k
  have hdiv : k * q + r₀ = 2 * m₀ := Nat.div_add_mod (2 * m₀) k
  have hrmod : r₀ < k := Nat.mod_lt (2 * m₀) (by omega)
  by_cases hr0 : 1 ≤ r₀
  · have hq2 : 2 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hfit : (r₀ - 1) + 1 ≤ a := by omega
    exact star_cycle_core hm0 hk3 hk_spec.2 hkmin rfl hq2 (by omega) (by omega)
      (eAStar a (r₀ - 1)) (eAStar_univ hfit)
      (fun S _ _ => eAStar_card_le hfit S) hcompat
  · have hr0' : r₀ = 0 := by omega
    have hk4 : 4 ≤ k := by
      by_contra hlt
      have hk3' : k = 3 := by omega
      have hdiv3 : 3 * q + r₀ = 2 * m₀ := hk3' ▸ hdiv
      have hd : 3 ∣ 2 * m₀ := ⟨q, by omega⟩
      have hd' : 3 ∣ m₀ := (show Nat.Coprime 3 2 by decide).dvd_of_dvd_mul_left hd
      exact hk_spec.2 (hk3' ▸ hd')
    have h3km : 3 * k ≤ 2 * m₀ := by
      by_cases h5 : 5 ≤ k
      · have := hk_double hm0 hkmin h5; omega
      · omega
    have hq3 : 3 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have ha3 : 3 ≤ a := by omega
    have hsum' : 1 + k * (q - 1) + a = 2 * m₀ := by
      have : k * (q - 1) = k * q - k := by rw [Nat.mul_sub, Nat.mul_one]
      omega
    exact star_cycle_core hm0 hk3 hk_spec.2 hkmin rfl (by omega) hsum' (le_refl a)
      (eACycle a ha3) (eACycle_univ ha3) (eACycle_card_le ha3) hcompat

lemma avoid_2m_odd {m : ℕ} (hm : 7 ≤ m) (hodd : m % 2 = 1) : ¬ P (2 * m) m := by
  have hmod : m % 6 = 1 ∨ m % 6 = 3 ∨ m % 6 = 5 := by omega
  rcases hmod with h1 | h3 | h5
  · apply avoid_of_graph (a := 2) (b := (2 * m - 2) / 3) (r := 0) (s := true.toNat) (mB := false)
      (by omega) (by simp; omega) (eAEmpty 2) (nAOpt 2 true)
      (eAEmpty_univ 2) (nAOpt_univ true (fun _ => by omega)) (by simp)
    intro S T heq
    rw [eAEmpty_card, nAOpt_card] at heq
    have hi : S.card ≤ 2 := by simpa using S.card_le_univ
    have hj : T.card ≤ (2 * m - 2) / 3 := by simpa using T.card_le_univ
    interval_cases hS : S.card <;> simp_all <;> omega
  · apply avoid_of_graph (a := 3) (b := (m - 1) / 2) (r := 0) (s := true.toNat) (mB := false)
      (by omega) (by simp; omega) (eAEmpty 3) (nAOpt 3 true)
      (eAEmpty_univ 3) (nAOpt_univ true (fun _ => by omega)) (by simp)
    intro S T heq
    rw [eAEmpty_card, nAOpt_card] at heq
    have hi : S.card ≤ 3 := by simpa using S.card_le_univ
    have hj : T.card ≤ (m - 1) / 2 := by simpa using T.card_le_univ
    interval_cases hS : S.card <;> simp_all <;> omega
  · apply avoid_of_graph (a := 2) (b := (2 * m - 4) / 3) (r := 1) (s := 2) (mB := false)
      (by omega) (by simp; omega) (eAClique 2) (some : Fin 2 → Option (Fin 2))
      (eAClique_univ (by omega)) (by ext z; simp) (by simp)
    intro S T heq
    have hnid : (S.image (some : Fin 2 → Option (Fin 2))).eraseNone = S := by
      ext z; simp
    rw [eAClique_card, hnid] at heq
    have hi : S.card ≤ 2 := by simpa using S.card_le_univ
    have hj : T.card ≤ (2 * m - 4) / 3 := by simpa using T.card_le_univ
    interval_cases hS : S.card <;> simp_all <;> omega

lemma avoid_2m_sub1_even {m : ℕ} (hm : 6 ≤ m) (heven : m % 2 = 0) : ¬ P (2 * m - 1) m := by
  have hmod : m % 6 = 0 ∨ m % 6 = 2 ∨ m % 6 = 4 := by omega
  rcases hmod with h0 | h2 | h4
  · apply avoid_of_graph (a := 2) (b := (2 * m - 3) / 3) (r := 1) (s := false.toNat) (mB := false)
      (by omega) (by simp; omega) (eAClique 2) (nAOpt 2 false)
      (eAClique_univ (by omega)) (nAOpt_univ false (by simp)) (by simp)
    intro S T heq
    rw [eAClique_card, nAOpt_card] at heq
    have hi : S.card ≤ 2 := by simpa using S.card_le_univ
    have hj : T.card ≤ (2 * m - 3) / 3 := by simpa using T.card_le_univ
    interval_cases hS : S.card <;> simp_all <;> omega
  · apply avoid_of_graph (a := 2) (b := (2 * m - 4) / 3) (r := 0) (s := true.toNat) (mB := true)
      (by omega) (by simp; omega) (eAEmpty 2) (nAOpt 2 true)
      (eAEmpty_univ 2) (nAOpt_univ true (fun _ => by omega)) (fun _ => by omega)
    intro S T heq
    rw [eAEmpty_card, nAOpt_card] at heq
    have hi : S.card ≤ 2 := by simpa using S.card_le_univ
    have hj : T.card ≤ (2 * m - 4) / 3 := by simpa using T.card_le_univ
    interval_cases hS : S.card <;> simp_all <;> split_ifs at heq <;> omega
  · apply avoid_of_graph (a := 3) (b := (m - 2) / 2) (r := 0) (s := true.toNat) (mB := true)
      (by omega) (by simp; omega) (eAEmpty 3) (nAOpt 3 true)
      (eAEmpty_univ 3) (nAOpt_univ true (fun _ => by omega)) (fun _ => by omega)
    intro S T heq
    rw [eAEmpty_card, nAOpt_card] at heq
    have hi : S.card ≤ 3 := by simpa using S.card_le_univ
    have hj : T.card ≤ (m - 2) / 2 := by simpa using T.card_le_univ
    interval_cases hS : S.card <;> simp_all <;> split_ifs at heq <;> omega

lemma avoid_2m_sub2_odd {m : ℕ} (hm : 7 ≤ m) (hodd : m % 2 = 1) : ¬ P (2 * m - 2) m := by
  apply avoid_of_graph (a := 1) (b := m - 2) (r := 0) (s := true.toNat) (mB := false)
    (by omega) (by simp; omega) (eAEmpty 1) (nAOpt 1 true)
    (eAEmpty_univ 1) (nAOpt_univ true (fun _ => by omega)) (by simp)
  intro S T heq
  rw [eAEmpty_card, nAOpt_card] at heq
  have hi : S.card ≤ 1 := by simpa using S.card_le_univ
  have hj : T.card ≤ m - 2 := by simpa using T.card_le_univ
  interval_cases hS : S.card <;> simp_all <;> omega

end OMA.P_opg_exact_colorings_of_graphs_R2_H1_R1_H1

theorem OMA.solution : OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1.H1 := by
  intro c m hc _hm _hlt hle h2m _possible
  have hcases : c = 2 * m ∨ c = 2 * m - 1 ∨ c = 2 * m - 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · by_cases hev : m % 2 = 0
    · simpa using OMA.P_opg_exact_colorings_of_graphs_R2_H1_R1_H1.star_cycle_avoid
        m (by omega) hev false false (by simp)
    · exact OMA.P_opg_exact_colorings_of_graphs_R2_H1_R1_H1.avoid_2m_odd (by omega) (by omega)
  · by_cases hev : m % 2 = 0
    · exact OMA.P_opg_exact_colorings_of_graphs_R2_H1_R1_H1.avoid_2m_sub1_even (by omega) hev
    · have h := OMA.P_opg_exact_colorings_of_graphs_R2_H1_R1_H1.star_cycle_avoid
        (m - 1) (by omega) (by omega) true false (by simp)
      convert h using 2 <;> simp <;> omega
  · by_cases hev : m % 2 = 0
    · have h := OMA.P_opg_exact_colorings_of_graphs_R2_H1_R1_H1.star_cycle_avoid
        (m - 2) (by omega) (by omega) true true (fun _ => rfl)
      convert h using 2 <;> simp <;> omega
    · exact OMA.P_opg_exact_colorings_of_graphs_R2_H1_R1_H1.avoid_2m_sub2_odd (by omega) (by omega)
