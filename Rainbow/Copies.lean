import Rainbow.Separated

namespace Rainbow.Crown
open Finset
open scoped Classical
variable {W : Type*} [DecidableEq W] {X R Q K I : Finset W} {E D : Finset (W × W)}
  {G : W → W → Prop} {r : W → ℕ} {x y z : W}

variable {J : Type*} [Fintype J] [DecidableEq J]

def copies (G : W → W → Prop) (x y : J × W) : Prop :=
  x.1 = y.1 ∧ G x.2 y.2

noncomputable def repeatSet (J : Type*) [Fintype J] (X : Finset W) :=
  (univ : Finset J) ×ˢ X

omit [DecidableEq J] [DecidableEq W] in
lemma rep {p : J × W} : p ∈ repeatSet J X ↔ p.2 ∈ X := by
  simp [repeatSet]

lemma lift_cut (no : ¬ Graph.HasCycle G (X \ Q)) (op : OpenAt X Q G) :
    ¬ Graph.HasCycle (copies G) (repeatSet J X \ repeatSet J Q) ∧
    OpenAt (repeatSet J X) (repeatSet J Q) (copies G) := by
  constructor
  · rintro ⟨l,f,h,c,i,v⟩
    have same (j) (hj : j < l) : (f j).1 = (f 0).1 := by
      induction j with
      | zero => rfl
      | succ j ih => exact (v j (by omega)).2.1.symm.trans (ih (by omega))
    refine no ⟨l,fun j => (f j).2,h,congrArg Prod.snd c,?_,?_⟩
    · intro a ha b hb e
      exact i ha hb (Prod.ext ((same a (mem_range.mp ha)).trans (same b (mem_range.mp hb)).symm) e)
    intro j hj
    obtain ⟨a,b⟩ := mem_sdiff.mp (v j hj).1
    exact ⟨mem_sdiff.mpr ⟨rep.mp a,fun e => b (rep.mpr e)⟩,(v j hj).2.2⟩
  intro x hx y hy z hz a b
  exact Prod.ext (a.1.symm.trans b.1) (op _ (rep.mp hx) _ (rep.mp hy) _ (rep.mp hz) a.2 b.2)

theorem repeat_screen (s : Corridor.Screen X G) :
    Corridor.Screen (repeatSet J X) (copies G) := by
  obtain ⟨Q,sub,no,op⟩ := s
  exact ⟨repeatSet J Q,fun _ hx => rep.mpr (sub (rep.mp hx)),lift_cut no op⟩

noncomputable def piece (i : J) (X : Finset W) := X.image (Prod.mk i)

omit [Fintype J] in
lemma back (i : J) (a : Quiet (piece i X) (copies G)) : Quiet X G := by
  obtain ⟨D,_,no,op,q⟩ := a
  let A := X.filter fun x => (i,x) ∈ D
  have mem (x) (hx : x ∈ X) : (i,x) ∈ piece i X := mem_image_of_mem _ hx
  have ins (x) (hx : x ∈ A) : (i,x) ∈ D := (mem_filter.mp hx).2
  refine ⟨A,filter_subset ..,?_,fun x hx y hy z hz e f =>
    congrArg Prod.snd (op _ (mem x hx) _ (ins y hy) _ (ins z hz) ⟨rfl,e⟩ ⟨rfl,f⟩),
    fun x hx y hy g => q _ (ins x hx) _ (ins y hy) ⟨rfl,g⟩⟩
  rintro ⟨l,f,h,c,t,u⟩
  refine no ⟨l,fun j => (i,f j),h,congrArg (Prod.mk i) c,
    fun _ hi _ hj e => t hi hj (congrArg Prod.snd e),?_⟩
  intro j hj
  obtain ⟨m,d⟩ := mem_sdiff.mp (u j hj).1
  exact ⟨mem_sdiff.mpr ⟨mem _ m,fun e => d (mem_filter.mpr ⟨m,e⟩)⟩,rfl,(u j hj).2⟩

theorem repeated [Nontrivial J] :
    Test (repeatSet J X) (copies G) ↔ Quiet X G := by
  constructor
  · intro ok
    obtain ⟨i,j,ne⟩ := exists_pair_ne J
    have side (i : J) (x : J × W) (hx : x ∈ piece i X) : x.1 = i ∧ x.2 ∈ X := by
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact ⟨rfl,hy⟩
    have sub (i : J) : piece i X ⊆ repeatSet J X := fun _ hx => rep.mpr (side i _ hx).2
    have a : Apart (piece i X) (piece j X) (copies G) := by
      refine ⟨disjoint_left.mpr fun x hx hy => ne ((side _ x hx).1.symm.trans (side _ x hy).1),?_⟩
      intro x hx y hy
      have d : x.1 ≠ y.1 := fun e => ne ((side _ x hx).1.symm.trans (e.trans (side _ y hy).1))
      exact ⟨fun p => d p.1,fun p => d p.1.symm⟩
    exact (at_most_one a (restrict (union_subset (sub i) (sub j)) ok)).elim (back i) (back j)
  rintro ⟨Q,s,no,op,q⟩
  have z := lift_cut (J:=J) no op
  exact ⟨repeatSet J Q,fun _ hx => rep.mpr (s (rep.mp hx)),z.1,z.2,
    fun _ hx _ hy e => (q _ (rep.mp hx) _ (rep.mp hy) e.2).elim⟩

end Rainbow.Crown
