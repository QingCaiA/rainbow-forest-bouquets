import Rainbow.Layout

namespace Rainbow.Crown
open Finset
open scoped Classical
variable {W : Type*} [DecidableEq W] {X R Q K I : Finset W} {E D : Finset (W × W)}
  {G : W → W → Prop} {r : W → ℕ} {x y z : W}

def OpenAt (X Q : Finset W) (G : W → W → Prop) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Q, ∀ z ∈ Q, G x y → G x z → y = z

structure Record (K Q X : Finset W) (E : Finset (W × W)) (G : W → W → Prop)
    (R : Finset W) (r : W → ℕ) : Prop extends Layout X E R r where
  orig : R ⊆ Q
  keep : K ∩ Q ⊆ R
  reserved : ∀ x ∈ K, x ∉ Q → ∀ y ∈ R, r x = r y → G x y
  collision : ∀ x ∈ K, x ∉ Q → ∀ y ∈ K, y ∉ Q → r x = r y →
    x = y ∨ ∃ a ∈ K ∩ Q, G x a

omit [DecidableEq W] in
lemma coding (K : Finset W) (level : W → ℕ) :
    ∃ f : W → ℕ, Set.InjOn f ↑K ∧ ∀ x ∈ K, ∀ y ∈ K, level x < level y → f x < f y := by
  classical
  let u := Fintype.equivFin ↥K
  let b := Fintype.card ↥K
  let g := fun x => if h : x ∈ K then (u ⟨x,h⟩).val else 0
  have small (x) (hx : x ∈ K) : g x < b := by
    dsimp [g]; rw [dif_pos hx]; exact Fin.isLt _
  let f := fun x => level x*b + g x
  have strict (x) (hx : x ∈ K) (y) (_ : y ∈ K) (e : level x < level y) : f x < f y := by
    have a := Nat.mul_le_mul_right b e
    rw [Nat.succ_mul] at a
    unfold f
    have := small x hx
    omega
  refine ⟨f,?_,strict⟩
  intro x hx y hy eq
  rcases lt_trichotomy (level x) (level y) with z|z|z
  · exact ((strict _ hx _ hy z).ne eq).elim
  · dsimp only [f] at eq
    rw [z] at eq
    have same := Nat.add_left_cancel eq
    dsimp only [g] at same
    change x ∈ K at hx
    change y ∈ K at hy
    rw [dif_pos hx,dif_pos hy] at same
    exact congrArg Subtype.val (u.injective (Fin.ext same))
  exact ((strict _ hy _ hx z).ne eq.symm).elim

lemma base (t : ForestOver ∅ ∅ K D) (g : ∀ x y, Adj D x y → G x y)
    (op : OpenAt K Q G) : ∃ R r, Record K Q K D G R r := by
  let A := K ∩ Q
  obtain ⟨d,up,unique⟩ := depth t
  have options (x) : ∃ z, (z = x ∨ z ∈ A ∧ Adj D x z) ∧
      (x ∈ A → z = x) ∧ (x ∈ K → x ∉ Q → ∀ y ∈ A, Adj D x y → z = y) := by
    by_cases a : x ∈ A
    · exact ⟨x,.inl rfl,fun _ => rfl,fun _ e => (e (mem_inter.mp a).2).elim⟩
    by_cases b : ∃ z ∈ A, Adj D x z
    · obtain ⟨z,hz,e⟩ := b
      exact ⟨z,.inr ⟨hz,e⟩,fun o => (a o).elim,fun k _ y hy f =>
        op x k z (mem_inter.mp hz).2 y (mem_inter.mp hy).2 (g _ _ e) (g _ _ f)⟩
    exact ⟨x,.inl rfl,fun _ => rfl,fun _ _ y hy e => (b ⟨y,hy,e⟩).elim⟩
  choose a ok using options
  have ins (x) (hx : x ∈ K) : a x ∈ K := (ok x).1.elim
    (fun e => e.symm ▸ hx) (fun u => (mem_inter.mp u.1).1)
  let l := fun x => 2*d x + if x ∈ A then 0 else 1
  obtain ⟨f,inj,strict⟩ := coding K l
  let r := f ∘ a
  have read (x) (hx : x ∈ A) : a x = x := (ok x).2.1 hx
  have eq (x) (hx : x ∈ K) (y) (hy : y ∈ K) (e : r x = r y) :=
    inj (ins x hx) (ins y hy) e
  have clean (x) (hx : x ∈ K \ A) : x ∉ Q := fun e => (mem_sdiff.mp hx).2
    (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,e⟩)
  have grow (x) (hx : x ∈ K \ A) (y) (hy : y ∈ K \ A) (e : (x,y) ∈ D) :
      r x < r y := by
    apply strict _ (ins _ (mem_sdiff.mp hx).1) _ (ins _ (mem_sdiff.mp hy).1)
    have xx : l (a x) ≤ 2*d x + 2 := by
      rcases (ok x).1 with u|⟨v,b|b⟩
      · rw [u];unfold l;split <;> omega
      · unfold l;rw [if_pos v,up _ _ b];omega
      · unfold l;rw [if_pos v,up _ _ b];omega
    have inc := up _ _ e
    rcases (ok y).1 with u|⟨v,b|b⟩
    · rw [u];unfold l at *;rw [if_neg (mem_sdiff.mp hy).2];omega
    · unfold l at *;rw [if_pos v,up _ _ b];omega
    · exact ((mem_sdiff.mp hx).2 ((unique _ _ _ b e) ▸ v)).elim
  refine ⟨A,r,⟨⟨inter_subset_left,?_,?_,?_⟩,inter_subset_right,Subset.rfl,?_,?_⟩⟩
  · intro x hx y hy e
    exact (read _ hx).symm.trans ((eq _ (mem_inter.mp hx).1 _ (mem_inter.mp hy).1 e).trans (read _ hy))
  · intro x hx y hy e
    exact congrArg f (((ok x).2.2 (mem_sdiff.mp hx).1 (clean x hx) y hy e).trans (read y hy).symm)
  · intro T ts ne
    obtain ⟨x,hx,m⟩ := exists_max_image T r ne
    have arc (y) (hy : y ∈ T) (e : Adj D x y) : (y,x) ∈ D :=
      e.resolve_left fun b => not_lt_of_ge (m _ hy) (grow _ (ts hx) _ (ts hy) b)
    exact ⟨x,hx,fun y hy e => ⟨m _ hy,fun z hz b => unique _ _ _ (arc _ hz b) (arc _ hy e)⟩⟩
  · intro x hx o y hy e
    have u := (eq x hx y (mem_inter.mp hy).1 e).trans (read _ hy)
    rcases (ok x).1 with b|⟨_,b⟩
    · exact (o ((u.symm.trans b) ▸ (mem_inter.mp hy).2)).elim
    rw [← u];exact g _ _ b
  intro x hx o y hy n e
  have z := eq x hx y hy e
  rcases (ok x).1 with b|⟨v,d'⟩
  · rcases (ok y).1 with e'|⟨a',_⟩
    · exact .inl (b.symm.trans (z.trans e'))
    exact (o ((z.symm.trans b) ▸ (mem_inter.mp a').2)).elim
  exact .inr ⟨_,v,g _ _ d'⟩

end Rainbow.Crown
