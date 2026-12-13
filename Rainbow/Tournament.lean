import Rainbow.Basic

namespace Rainbow.Crown
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] {T : Finset V} {m : ℕ}

noncomputable def predSet (T : Finset V) (R : V → V → Prop) (y : V) :=
  (T.erase y).filter fun x => R x y

lemma mem_pred {R : V → V → Prop} {x y : V} (h : x ∈ predSet T R y) :
    x ≠ y ∧ x ∈ T ∧ R x y := by
  have z := mem_filter.mp h
  exact ⟨(mem_erase.mp z.1).1,(mem_erase.mp z.1).2,z.2⟩

lemma sink (R : V → V → Prop)
    (conn : ∀ x ∈ T, ∀ y ∈ T, R x y ∨ R y x)
    (big : 2*m ≤ T.card) (p : 0 < m) :
    ∃ y ∈ T, m ≤ (predSet T R y).card := by
  let N := fun y => T.filter fun x => R x y
  let M := fun x => T.filter fun y => R x y
  have eq : (∑ y ∈ T, (N y).card) = ∑ x ∈ T, (M x).card := by
    simp only [N,M,card_eq_sum_ones,sum_filter]
    rw [sum_comm]
  have more (x) (hx : x ∈ T) : T.card + 1 ≤ (N x).card + (M x).card := by
    have all : T ⊆ N x ∪ M x := fun y hy =>
      (conn y hy x hx).elim (fun e => mem_union_left _ (mem_filter.mpr ⟨hy,e⟩))
        (fun e => mem_union_right _ (mem_filter.mpr ⟨hy,e⟩))
    have r := or_self_iff.mp (conn x hx x hx)
    have hit : 1 ≤ (N x ∩ M x).card := card_pos.mpr
      ⟨x,mem_inter.mpr ⟨mem_filter.mpr ⟨hx,r⟩,mem_filter.mpr ⟨hx,r⟩⟩⟩
    exact (Nat.add_le_add (card_le_card all) hit).trans_eq (card_union_add_card_inter ..)
  by_contra! no
  have cap (x) (hx : x ∈ T) : (N x).card ≤ m := by
    have h := no x hx
    unfold predSet at h
    rw [filter_erase] at h
    have := card_erase_add_one (show x ∈ N x from mem_filter.mpr ⟨hx,or_self_iff.mp (conn x hx x hx)⟩)
    change ((N x).erase x).card < m at h
    omega
  have a := sum_le_sum more
  have z := sum_le_sum cap
  rw [sum_const,smul_eq_mul,sum_add_distrib,← eq] at a
  rw [sum_const,smul_eq_mul] at z
  have w := Nat.mul_lt_mul_of_pos_left (show 2*m < T.card+1 by omega)
    (show 0 < T.card by omega)
  linarith only [a,z,w]

end Rainbow.Crown
