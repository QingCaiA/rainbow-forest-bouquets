import Rainbow.Alternative
import Rainbow.Place

namespace Rainbow.Crown
open Finset
open scoped Classical
variable {W : Type*} [DecidableEq W] {X R Q K I : Finset W} {E D : Finset (W × W)}
  {G : W → W → Prop} {r : W → ℕ} {x y z : W}
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
    {c : V → V → C} {f : W → V} {t : ℕ → V} {P : ℕ → ℕ → Finset V}
    {S : Finset V} {h d m : ℕ}
open Layer Filter
variable {B : Finset C} {b A : ℕ} {L : Finset W} {F : Finset (W × W)}

lemma dispersed (o : Orchards X E) (H : Caps c S B b A)
    (many : (5*h*h+2)*b < (abundant c S h).card)
    (hh : 3 ≤ h) (size : 2*X.card ≤ h) : Placed c S X E := by
  let T := abundant c S h
  have ts : T ⊆ S := fun _ hx => (mem_abundant.mp hx).1
  have loss : T.card ≤ (layer c h T h).card+h*(5*h*b) :=
    deep_loss (H.sub ts Subset.rfl) hh (F:=∅) (by simp) h
  have seed : (layer c h T h).Nonempty := by
    apply card_pos.mp
    change (5*h*h+2)*b < T.card at many
    linarith only [H.pos,loss,many]
  obtain ⟨v,hv⟩ := seed
  obtain ⟨K,D,t,p⟩ := o
  have empty : Placed c (layer c h T h) (∅ : Finset W) ∅ :=
    ⟨fun _ => v,by simp,by simp,by simp⟩
  have lim := card_le_card p.mono.1
  have pl : Placed c T K D := fringe_layers t (by simp) (by simp) empty
    ⟨v,hv⟩ 0 (by omega)
  obtain ⟨z,e⟩ := t.info .empty
  exact place_bouquets p (by omega) e pl ts (fun _ hx => (mem_abundant.mp hx).2) (by omega)

def Ready (X : Finset W) (E : Finset (W × W)) (m : ℕ) : Prop :=
  Orchards X E ∧ ∃ R r, Layout X E R r ∧ UniqueEdge E R ∧ ∀ x ∈ X, r x < m

theorem finite (p : Ready X E m) (H : Caps c S B b A) (hh : 3 ≤ h) (wide : 2^m ≤ h)
    (size : 2*X.card ≤ h) (ab : b ≤ A) (ns : S.card^2 ≤ b^3)
    (big : Excess c S B h (price h m) b A) : Placed c S X E := by
  rcases root_choice H hh ab ns big with z|z
  · exact dispersed p.1 H z hh size
  let T := (abundant c S h).filter fun v => price h m*b < (nbr c S B v).card
  have ts : T ⊆ S := fun _ a => (mem_abundant.mp (mem_filter.mp a).1).1
  obtain ⟨t,P,tower,_⟩ := tiers (m:=m) (h:=h) H ts (nbr c S B)
    (fun _ _ => Subset.rfl) (fun _ a => (mem_filter.mp a).2) (wide.trans z.le)
  obtain ⟨o,R,r,cfg,one,bound⟩ := p
  obtain ⟨few,ends,ori⟩ := raw o
  exact place tower H.sym ori cfg one bound (by omega) (few.trans size) ends

theorem joint (m h : ℕ) (hh : 3 ≤ h) (wide : 2^m ≤ h) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ k : ℕ in atTop,
      let n := ⌊scale k/D⌋₊
      ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
        (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
        ∀ c : Fin n → Fin n → Fin k, Matches w c →
        ∀ (W : Type*) [DecidableEq W] (X L : Finset W) (E F : Finset (W × W)),
        Ready X E m → ForestOver X E L F → 2*L.card ≤ h → Copy c L F := by
  let R := roomRate h (price h m)
  let U := logarithmic (rootRate h)
  obtain ⟨D,hd,hb⟩ := eventual_strong (R+40*h^3) U
  refine ⟨D,hd,?_⟩
  filter_upwards [hb,eventually_ge_atTop 1] with k budget hk
  let n := ⌊scale k/D⌋₊
  obtain ⟨_,b,A,w,B,ws,bp,ba,ab,ns,wa,wb,large⟩ := budget
  refine ⟨w,ws,any_budget hk w ws,?_⟩
  rintro c ⟨hs,hw⟩ W _ X L E F p fringe lim
  have H : Caps c univ B b A :=
    ⟨hs,bp,ba,fun i => (hw i).le.trans (Nat.mul_le_mul_left _ (wa i)),
      fun i hi => (hw i).le.trans (Nat.mul_le_mul_left _ (wb i hi))⟩
  have total : mass c univ B = 2 * ∑ i ∈ B, w i := by
    rw [mass_sum,mul_sum]
    exact sum_congr rfl fun i _ => hw i
  let S := layer c h univ h
  have sub : S ⊆ univ := subset_univ _
  have size : S.card ≤ n := by simpa using card_le_card sub
  have loss : mass c univ B ≤ mass c S B + h*(40*h^2*b^2) := layer_mass (peel H hh) h
  rw [total] at loss
  have pay := Nat.cast_le (α:=ℝ) |>.mpr loss
  have logs : Real.log S.card ≤ Real.log n := by simpa using logCard_mono sub
  have big : Excess c S B h (price h m) b A := by
    change ((R+40*h^3:ℕ):ℝ)*b^2 + U*A*(1+Real.log n) < ∑ i ∈ B, (w i:ℝ) at large
    push_cast at pay large
    change (R:ℝ)*b^2 + U*A*(1+Real.log S.card) < (mass c S B:ℝ)
    linarith only [large,pay,mul_le_mul_of_nonneg_left logs
      (by positivity : 0 ≤ (U:ℝ)*A),show 0 ≤ ∑ i ∈ B, (w i:ℝ) from
        sum_nonneg fun i _ => Nat.cast_nonneg _]
  have seed : S.Nonempty := by
    by_contra e
    rw [not_nonempty_iff_eq_empty.mp e] at big
    simp only [Excess,mass,pairs,empty_product,filter_empty,card_empty,Nat.cast_zero,
      Real.log_zero] at big
    exact (not_lt_of_ge (by positivity) big)
  have pl := finite p (H.sub sub Subset.rfl) hh wide
    ((Nat.mul_le_mul_left 2 (card_le_card fringe.mono.1)).trans lim) ab
    ((Nat.pow_le_pow_left size 2).trans ns) big
  obtain ⟨z,e,_⟩ := raw p.1
  obtain ⟨f,_,a,g⟩ := fringe_layers fringe z e pl seed 0 (by omega)
  exact ⟨f,a,g⟩

end Rainbow.Crown
