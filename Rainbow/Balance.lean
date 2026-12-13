import Rainbow.Opposite

/-! Opposite failures on a rectangle are simultaneously expensive even
when the two sets overlap. -/
namespace Rainbow.Crown
open Finset
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T Y Z : Finset V} {c : V → V → C} {B : Finset C} {b A h q d m i j : ℕ} {v w : V}

lemma blocked (H : Caps c S B b A) (hw : w ∈ S)
    (vy : Y ⊆ nbr c S B v) (wz : Z ⊆ nbr c S B w)
    (no : ∀ y ∈ Y, ¬ FinishAt c Z w h y) :
    ∃ (L : V → Finset C) (E : V → Finset V),
      (∀ x, (L x).card ≤ h) ∧ (∀ x, (E x).card ≤ h+h*b+b) ∧
      ∀ y ∈ Y, ∀ z ∈ Z, y ≠ z → z ∉ E y → y ∉ E z → c y z ∈ L y := by
  have fail (y : V) : ∃ (U : Finset V) (F : Finset C),
      U.card ≤ h ∧ F.card ≤ h ∧ (y ∈ Y → ∀ x ∈ Z, x ∉ U →
        c w x ∉ F → c y x ≠ c w x → c y x ∈ F) := by
    by_cases a : y ∈ Y
    · have e := no y a
      unfold FinishAt at e
      push_neg at e
      obtain ⟨U,F,u,f,p⟩ := e
      exact ⟨U,F,u,f,fun _ x hx xu ok ne => Classical.byContradiction
        fun bad => ne (p x hx xu bad ok)⟩
    exact ⟨∅,∅,by simp,by simp,fun e => (a e).elim⟩
  choose U F prop using fail
  let C' := fun z => if z ∈ Z then nbr c S {c w z} z else ∅
  let E := fun y => U y ∪ nbr c S (B ∩ F y) w ∪ C' y
  refine ⟨F,E,fun x => (prop x).2.1,?_,?_⟩
  · intro x
    have cost : (C' x).card ≤ b := by
      dsimp only [C']
      split
      · next a =>
          exact degree_bound H.sym (mem_nbr.mp (wz a)).1
            (H.small _ (mem_nbr.mp (wz a)).2.2)
      · simp
    exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add (prop x).1 (fee H hw _ (prop x).2.1))) cost)
  intro y hy z hz ne yz zy
  obtain ⟨zs,w',col⟩ := mem_nbr.mp (wz hz)
  apply (prop y).2.2 hy z hz
  · exact fun e => yz (mem_union_left _ (mem_union_left _ e))
  · exact fun e => yz (mem_union_left _ (mem_union_right _
      (mem_nbr.mpr ⟨zs,w',mem_inter.mpr ⟨col,e⟩⟩)))
  intro e
  apply zy
  apply mem_union_right
  rw [show C' z = nbr c S {c w z} z by simp [C',hz]]
  exact mem_nbr.mpr ⟨(mem_nbr.mp (vy hy)).1,ne.symm,mem_singleton.mpr ((H.sym z y).trans e)⟩

noncomputable def cost (h : ℕ) := 32*(h+1)

theorem opposite (H : Caps c S B b A) (hv : v ∈ S) (hw : w ∈ S)
    (vy : Y ⊆ nbr c S B v) (wz : Z ⊆ nbr c S B w)
    (no : ∀ y ∈ Y, ¬ FinishAt c Z w h y) (rev : ∀ z ∈ Z, ¬ FinishAt c Y v h z) :
    Y.card ≤ cost h*b ∨ Z.card ≤ cost h*b := by
  obtain ⟨F,U,f,u,p⟩ := blocked H hw vy wz no
  obtain ⟨G,D,g,d,r⟩ := blocked H hv wz vy rev
  have sub : Y ∪ Z ⊆ S := union_subset (vy.trans (filter_subset _ _)) (wz.trans (filter_subset _ _))
  have z := rectangle H sub subset_union_left subset_union_right
    (fun x => F x ∪ G x) (fun x => U x ∪ D x)
    (fun x _ => (card_union_le ..).trans (Nat.add_le_add (f x) (g x)))
    (fun x _ => (card_union_le ..).trans (Nat.add_le_add (u x) (d x)))
    (fun y hy z hz ne a b' =>
      ⟨mem_union_left _ (p y hy z hz ne (fun e => a (mem_union_left _ e))
        (fun e => b' (mem_union_left _ e))),
        mem_union_right _ (by rw [H.sym]; exact r z hz y hy ne.symm (fun e => b' (mem_union_right _ e)) (fun e => a (mem_union_right _ e)))⟩)
  let k := 1 + 2*((h+h*b+b)+(h+h*b+b)) + 2*(h+h)*b
  have le : 2*k ≤ cost h*b := by
    unfold k cost
    linarith only [H.pos,Nat.mul_le_mul_left h H.pos]
  have bound := z.trans (Nat.mul_le_mul_right k (card_union_le _ _))
  by_contra! big
  have a := Nat.mul_lt_mul_of_pos_left (le.trans_lt big.1) (show 0 < Z.card by omega)
  have e := Nat.mul_lt_mul_of_pos_left (le.trans_lt big.2) (show 0 < Y.card by omega)
  linarith only [bound,a,e]

omit [DecidableEq V] [DecidableEq C] in
lemma shrink {T' : Finset V} (p : FinishAt c T v h w) (sub : T ⊆ T') :
    FinishAt c T' v h w := by
  intro U F u f
  obtain ⟨x,hx,k⟩ := p U F u f
  exact ⟨x,sub hx,k⟩

noncomputable def good (c : V → V → C) (Y Z : Finset V) (w : V) (h : ℕ) :=
  Y.filter (FinishAt c Z w h)

lemma compare (H : Caps c S B b A) (hv : v ∈ S) (hw : w ∈ S)
    (vy : Y ⊆ nbr c S B v) (wz : Z ⊆ nbr c S B w) (h : ℕ) :
    Y.card ≤ (good c Y Z w h).card + cost h*b ∨
    Z.card ≤ (good c Z Y v h).card + cost h*b := by
  let U := Y \ good c Y Z w h
  let D := Z \ good c Z Y v h
  have o := opposite (h:=h) H hv hw (sdiff_subset.trans vy) (sdiff_subset.trans wz)
    (Y:=U) (Z:=D)
    (fun _ hy e => (mem_sdiff.mp hy).2 (mem_filter.mpr
      ⟨(mem_sdiff.mp hy).1,shrink e sdiff_subset⟩))
    (fun _ hz e => (mem_sdiff.mp hz).2 (mem_filter.mpr
      ⟨(mem_sdiff.mp hz).1,shrink e sdiff_subset⟩))
  exact o.imp (fun a => by have := card_le_card_sdiff_add_card (s:=Y) (t:=good c Y Z w h)
                           unfold U at a; omega)
    (fun a => by have := card_le_card_sdiff_add_card (s:=Z) (t:=good c Z Y v h)
                 unfold D at a; omega)

end Rainbow.Crown
