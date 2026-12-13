import Rainbow.Boundary

/-! A binary law on pieces with no edges between them. No relation is
assumed between the histograms that might force the individual pieces. -/
namespace Rainbow.Crown
open Finset
open scoped Classical
variable {W : Type*} [DecidableEq W] {X R Q K I : Finset W} {E D : Finset (W × W)}
  {G : W → W → Prop} {r : W → ℕ} {x y z : W}
variable {Y A B : Finset W}

def Quiet (X : Finset W) (G : W → W → Prop) : Prop :=
  ∃ A ⊆ X, ¬ Graph.HasCycle G (X \ A) ∧ OpenAt X A G ∧
    ∀ x ∈ A, ∀ y ∈ A, ¬ G x y

def Apart (X Y : Finset W) (G : W → W → Prop) : Prop :=
  Disjoint X Y ∧ ∀ x ∈ X, ∀ y ∈ Y, ¬ G x y ∧ ¬ G y x

omit [DecidableEq W] in
lemma exchange (a : Apart X Y G) : Apart Y X G :=
  ⟨a.1.symm,fun _ hy _ hx => (a.2 _ hx _ hy).symm⟩

lemma narrower (b : X ⊆ Y) (no : ¬ Graph.HasCycle G (Y \ Q)) :
    ¬ Graph.HasCycle G (X \ (Q ∩ X)) := by
  rintro ⟨l,f,hl,cl,i,p⟩
  apply no
  refine ⟨l,f,hl,cl,i,fun j hj => ?_⟩
  obtain ⟨u,e⟩ := p j hj
  obtain ⟨d,z⟩ := mem_sdiff.mp u
  exact ⟨mem_sdiff.mpr ⟨b d,fun h => z (mem_inter.mpr ⟨h,d⟩)⟩,e⟩

lemma restrict (b : X ⊆ Y) (z : Test Y G) : Test X G := by
  obtain ⟨Q,_,no,op,e⟩ := z
  exact ⟨Q ∩ X,inter_subset_right,narrower b no,
    fun x hx y hy a ha => op _ (b hx) _ (mem_inter.mp hy).1 _ (mem_inter.mp ha).1,
    fun x hx y hy u a ha c hc => e _ (mem_inter.mp hx).1 _ (mem_inter.mp hy).1 u
      _ (mem_inter.mp ha).1 _ (mem_inter.mp hc).1⟩

lemma at_most_one (a : Apart X Y G) (z : Test (X ∪ Y) G) : Quiet X G ∨ Quiet Y G := by
  obtain ⟨Q,_,no,op,e⟩ := z
  by_cases hit : ∃ x ∈ Q ∩ X, ∃ y ∈ Q ∩ X, G x y
  · obtain ⟨x,hx,y,hy,g⟩ := hit
    refine .inr ⟨Q ∩ Y,inter_subset_right,narrower (subset_union_right ..) no,
      fun v hv r hr s hs => op _ (mem_union_right _ hv) _ (mem_inter.mp hr).1
        _ (mem_inter.mp hs).1,?_⟩
    intro u hu v hv f
    have bad := disjoint_left.mp a.1 (mem_inter.mp hx).2
    rcases e _ (mem_inter.mp hx).1 _ (mem_inter.mp hy).1 g
        _ (mem_inter.mp hu).1 _ (mem_inter.mp hv).1 f with h|h
    · exact bad (h.1.symm ▸ (mem_inter.mp hu).2)
    exact bad (h.1.symm ▸ (mem_inter.mp hv).2)
  exact .inl ⟨Q ∩ X,inter_subset_right,narrower (subset_union_left ..) no,
    fun v hv r hr s hs => op _ (mem_union_left _ hv) _ (mem_inter.mp hr).1
      _ (mem_inter.mp hs).1,fun x hx y hy g => hit ⟨x,hx,y,hy,g⟩⟩

lemma side (a : Apart X Y G) (no : ¬ Graph.HasCycle G (X \ A))
    {l : ℕ} {f : ℕ → W} (p : Graph.Circuit G ((X ∪ Y) \ (A ∪ B)) f l) :
    f 0 ∉ X := by
  intro ini
  have each (j) (hj : j < l) : f j ∈ X := by
    induction j with
    | zero => exact ini
    | succ j ih =>
      have old := p.2.2.2 j (by omega)
      exact (mem_union.mp (mem_sdiff.mp (p.2.2.2 (j+1) hj).1).1).resolve_right
        fun y => (a.2 _ (ih (by omega)) _ y).1 old.2
  refine no ⟨l,f,p.1,p.2.1,p.2.2.1,fun j hj => ⟨mem_sdiff.mpr ⟨each j hj,fun h =>
    (mem_sdiff.mp (p.2.2.2 j hj).1).2 (mem_union_left _ h)⟩,(p.2.2.2 j hj).2⟩⟩

lemma merge (a : Apart X Y G) (l : Quiet X G) (r : Test Y G) : Test (X ∪ Y) G := by
  obtain ⟨A,ax,nx,px,void⟩ := l
  obtain ⟨B,by',ny,py,one⟩ := r
  have edge (x) (hx : x ∈ A ∪ B) (y) (hy : y ∈ A ∪ B) (e : G x y) : x ∈ B ∧ y ∈ B := by
    rcases mem_union.mp hx with u|u <;> rcases mem_union.mp hy with v|v
    · exact (void _ u _ v e).elim
    · exact ((a.2 _ (ax u) _ (by' v)).1 e).elim
    · exact ((a.2 _ (ax v) _ (by' u)).2 e).elim
    exact ⟨u,v⟩
  refine ⟨A ∪ B,union_subset_union ax by',?_,?_,fun x hx y hy e z hz w hw f =>
    one _ (edge _ hx _ hy e).1 _ (edge _ hx _ hy e).2 e _ (edge _ hz _ hw f).1
      _ (edge _ hz _ hw f).2 f⟩
  · rintro ⟨n,f,p⟩
    have q := (mem_sdiff.mp (p.2.2.2 0 (by have := p.1;omega)).1).1
    rcases mem_union.mp q with x|y
    · exact side a nx p x
    rw [union_comm X,union_comm A] at p
    exact side (exchange a) ny p y
  intro x hx y hy z hz e f
  rcases mem_union.mp hx with u|u
  · exact px x u y ((mem_union.mp hy).resolve_right fun v => (a.2 x u _ (by' v)).1 e)
      z ((mem_union.mp hz).resolve_right fun v => (a.2 x u _ (by' v)).1 f) e f
  exact py x u y ((mem_union.mp hy).resolve_left fun v => (a.2 _ (ax v) x u).2 e)
    z ((mem_union.mp hz).resolve_left fun v => (a.2 _ (ax v) x u).2 f) e f

theorem union_rule (a : Apart X Y G) :
    Test (X ∪ Y) G ↔ Test X G ∧ Test Y G ∧ (Quiet X G ∨ Quiet Y G) := by
  refine ⟨fun z => ⟨restrict (subset_union_left ..) z,restrict (subset_union_right ..) z,
    at_most_one a z⟩,?_⟩
  rintro ⟨x,y,b|b⟩
  · exact merge a b y
  rw [union_comm];exact merge (exchange a) b x

theorem union_order (a : Apart X Y G) (p : Family (X ∪ Y) G) :
    Top (X ∪ Y) G ↔ Test X G ∧ Test Y G ∧ (Quiet X G ∨ Quiet Y G) :=
  (classification p).1.trans (union_rule a)

end Rainbow.Crown
