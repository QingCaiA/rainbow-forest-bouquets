import Rainbow.Balance
import Rainbow.Tournament

/-! An ordered family of robust choices built backwards. -/
namespace Rainbow.Crown
open Finset
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T Y Z : Finset V} {c : V → V → C} {B : Finset C} {b A h q d m i j : ℕ} {v w : V}

noncomputable def pool (c : V → V → C) (Y : Finset V) (v : V) (h : ℕ) : ℕ → Finset V :=
  Nat.rec (motive := fun _ => Finset V) Y (fun _ T => good c T T v h)

omit [DecidableEq V] [DecidableEq C] in
lemma down (c : V → V → C) (Y : Finset V) (v : V) (h : ℕ) :
    Antitone (pool c Y v h) :=
  antitone_nat_of_succ_le fun _ => filter_subset _ _

omit [DecidableEq V] [DecidableEq C] in
lemma subpool : pool c Y v h j ⊆ Y := down c Y v h (Nat.zero_le j)

lemma remaining (H : Caps c S B b A) (hv : v ∈ S) (vy : Y ⊆ nbr c S B v)
    (h j : ℕ) : Y.card ≤ (pool c Y v h j).card + j*(cost h*b) := by
  induction j with
  | zero => simp [pool]
  | succ j ih =>
    have sub : pool c Y v h j ⊆ nbr c S B v := subpool.trans vy
    have e := or_self_iff.mp (compare H hv hv sub sub h)
    change (pool c Y v h j).card ≤ (pool c Y v h (j+1)).card + cost h*b at e
    rw [Nat.succ_mul]
    omega

structure Tiers (c : V → V → C) (S : Finset V) (h m : ℕ)
    (t : ℕ → V) (P : ℕ → ℕ → Finset V) : Prop where
  inside : ∀ i < m, t i ∈ S
  inj : ∀ i < m, ∀ j < m, t i = t j → i = j
  loc : ∀ i < m, P i 0 ⊆ S
  down : ∀ i < m, Antitone (P i)
  start : ∀ i < m, ∀ (U : Finset V) (F : Finset C), U.card ≤ h → F.card ≤ h →
    ∃ x ∈ P i h, x ∉ U ∧ c (t i) x ∉ F
  step : ∀ i j, i ≤ j → j < m → ∀ d < h, ∀ x ∈ P i (d+1), FinishAt c (P j d) (t j) h x

noncomputable def price (h m : ℕ) := (m+1)*(h+1)*cost h

theorem tiers (H : Caps c S B b A) (ts : T ⊆ S) (Y : V → Finset V)
    (sub : ∀ v ∈ T, Y v ⊆ nbr c S B v)
    (wide : ∀ v ∈ T, price h m*b < (Y v).card)
    (num : 2^m ≤ T.card) :
    ∃ t P, Tiers c S h m t P ∧ ∀ i < m, t i ∈ T ∧ P i 0 ⊆ Y (t i) := by
  induction m generalizing T Y with
  | zero =>
    obtain ⟨v,_⟩ := card_pos.mp (show 0 < T.card from num)
    exact ⟨fun _ => v,fun _ _ => ∅,⟨by simp,by simp,by simp,by simp,by simp,
      fun _ _ _ a => (Nat.not_lt_zero _ a).elim⟩,by simp⟩
  | succ m ih =>
    let Q := fun v => pool c (Y v) v h
    let D := fun v w => good c (Q v h) (Q w h) w h
    let R := fun v w => (Q v h).card ≤ (D v w).card + cost h*b
    have qs (v) (hv : v ∈ T) : Q v h ⊆ nbr c S B v := subpool.trans (sub v hv)
    have conn (v) (hv : v ∈ T) (w) (hw : w ∈ T) : R v w ∨ R w v :=
      compare H (ts hv) (ts hw) (qs v hv) (qs w hw) h
    rw [pow_succ'] at num
    obtain ⟨w,hw,large⟩ := sink R conn num (by positivity)
    let J := predSet T R w
    have jt : J ⊆ T := fun _ a => (mem_pred a).2.1
    let Z := fun v => good c (Y v) (Q w h) w h
    have zs (v) (hv : v ∈ J) : Z v ⊆ nbr c S B v := (filter_subset ..).trans (sub v (jt hv))
    have zw (v) (hv : v ∈ J) : price h m*b < (Z v).card := by
      have e := (mem_pred hv).2.2
      have y := wide v (jt hv)
      have loss := remaining H (ts (jt hv)) (sub v (jt hv)) h h
      have sub' : D v w ⊆ Z v := filter_subset_filter _ subpool
      have bnd := card_le_card sub'
      change (Q v h).card ≤ (D v w).card + cost h*b at e
      unfold Q at e
      unfold price at y ⊢
      linarith only [y,e,loss,bnd]
    obtain ⟨t,P,a,used⟩ := ih (jt.trans ts) Z zs zw large
    let u := fun i => if i = m then w else t i
    let L := fun i => if i = m then Q w else P i
    have atM : u m = w := if_pos rfl
    have pM : L m = Q w := if_pos rfl
    have atI (i) (hi : i < m) : u i = t i := if_neg hi.ne
    have pI (i) (hi : i < m) : L i = P i := if_neg hi.ne
    have ne (i) (hi : i < m) : t i ≠ w := (mem_pred (used i hi).1).1
    have info (i) (hi : i < m+1) : u i ∈ T ∧ L i 0 ⊆ Y (u i) := by
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|e
      · rw [atM,pM]; exact ⟨hw,Subset.rfl⟩
      rw [atI _ e,pI _ e]
      exact ⟨jt (used _ e).1,(used _ e).2.trans (filter_subset ..)⟩
    refine ⟨u,L,⟨fun i hi => ts (info i hi).1,?_,fun i hi =>
      ((info i hi).2.trans (sub _ (info i hi).1)).trans (filter_subset ..),?_,?_,?_⟩,info⟩
    · intro i hi j hj eq
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|e <;>
        rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|f
      · rfl
      · rw [atM,atI _ f] at eq;exact (ne _ f eq.symm).elim
      · rw [atI _ e,atM] at eq;exact (ne _ e eq).elim
      · rw [atI _ e,atI _ f] at eq;exact a.inj i e j f eq
    · intro i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|e
      · rw [pM];exact down ..
      rw [pI _ e];exact a.down _ e
    · intro i hi U F hu hf
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|e
      · rw [atM,pM]
        have loss := remaining H (ts hw) (sub w hw) h h
        have room : h+h*b < (Q w h).card := by
          have high := wide w hw
          unfold price cost at high loss
          unfold Q
          linarith only [loss,high,H.pos,Nat.mul_le_mul_left h H.pos,
            Nat.zero_le (i*(h+1)*(h+1)*b),Nat.zero_le ((h+1)*(h+1)*b),Nat.zero_le (h*h*b),Nat.zero_le (h*b)]
        obtain ⟨x,hx,out⟩ := not_subset.mp (show ¬ Q w h ⊆ U ∪ nbr c S (B ∩ F) w
          from fun incl => not_le_of_gt room ((card_le_card incl).trans
            ((card_union_le ..).trans (Nat.add_le_add hu (fee H (ts hw) F hf)))))
        obtain ⟨s,n,k⟩ := mem_nbr.mp (qs w hw hx)
        exact ⟨x,hx,fun e => out (mem_union_left _ e),fun e => out (mem_union_right _
          (mem_nbr.mpr ⟨s,n,mem_inter.mpr ⟨k,e⟩⟩))⟩
      rw [atI _ e,pI _ e];exact a.start i e U F hu hf
    · intro i j ij hj d dh x hx
      rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|f
      · rw [atM,pM]
        rcases ij.eq_or_lt with rfl|e
        · rw [pM] at hx;exact (mem_filter.mp hx).2
        rw [pI _ e] at hx
        have hit := (mem_filter.mp ((used i e).2 (a.down i e (Nat.zero_le _) hx))).2
        exact shrink hit (down _ _ _ _ dh.le)
      have e := ij.trans_lt f
      rw [atI _ f,pI _ f]
      rw [pI _ e] at hx
      exact a.step i j ij f d dh x hx

end Rainbow.Crown
