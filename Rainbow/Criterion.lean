import Rainbow.Attach
import Rainbow.Graph

namespace Rainbow.Crown
open Finset
open scoped Classical
variable {W : Type*} [DecidableEq W] {X R Q K I : Finset W} {E D : Finset (W × W)}
  {G : W → W → Prop} {r : W → ℕ} {x y z : W}

/-- Delete an open packing that induces at most one edge and leaves a forest. -/
def Test (X : Finset W) (G : W → W → Prop) : Prop :=
  ∃ Q ⊆ X, ¬ Graph.HasCycle G (X \ Q) ∧ OpenAt X Q G ∧
    ∀ x ∈ Q, ∀ y ∈ Q, G x y → ∀ z ∈ Q, ∀ w ∈ Q, G z w →
      (x=z ∧ y=w) ∨ (x=w ∧ y=z)

lemma record (t : ForestOver ∅ ∅ K D) (p : Bouquets K D X E)
    (g : ∀ x y, Adj E x y → G x y)
    (op : OpenAt K Q G) (hit : ¬ Graph.HasCycle G (X \ Q)) :
    ∃ U s, Record K Q X E G U s := by
  induction p with
  | start => exact base t g op
  | @add X E p l hl a cl inj root fresh ih =>
    have prev := (p.info ((t.info .empty).1.trans (show K.card ≤ 2*K.card by omega))
      (t.info .empty).2).2
    have old (x y) (e : Adj E x y) : G x y := g _ _
      (e.imp (mem_union_left _) (mem_union_left _))
    have next (x y) (e : Adj (ringEdges l a) x y) : G x y := g _ _
      (e.imp (mem_union_right _) (mem_union_right _))
    have hh : ¬ Graph.HasCycle G (X \ Q) := by
      rintro ⟨m,b,bm,cb,bi,hb⟩
      exact hit ⟨m,b,bm,cb,bi,fun i hi => ⟨sdiff_subset_sdiff (subset_union_left ..)
        Subset.rfl (hb i hi).1,(hb i hi).2⟩⟩
    obtain ⟨R,r,rec'⟩ := ih old hh
    apply attach hl cl inj root fresh p.mono.1 prev rec' op next
    by_contra! miss
    exact hit ⟨l,a,hl,cl,inj,fun i hi =>
      ⟨mem_sdiff.mpr ⟨mem_union_right _ (mem_image_of_mem _ (mem_range.mpr hi)),miss i hi⟩,
       next _ _ (.inl (mem_image_of_mem _ (mem_range.mpr hi)))⟩⟩

theorem compile_test (o : Orchards X E) {L : Finset W} (sub : X ⊆ L)
    (cov : ∀ x y, Adj E x y → G x y) (cut : Test L G) :
    Ordered X E := by
  obtain ⟨Q,_,hit,op,one⟩ := cut
  have orient := (raw o).2.2
  obtain ⟨K,D,t,p⟩ := o
  have hh : ¬ Graph.HasCycle G (X \ Q) := by
    rintro ⟨m,b,bm,cb,bi,hb⟩
    exact hit ⟨m,b,bm,cb,bi,fun i hi => ⟨sdiff_subset_sdiff sub Subset.rfl (hb i hi).1,(hb i hi).2⟩⟩
  obtain ⟨R,r,e⟩ := record t p cov (fun x h => op x (sub (p.mono.1 h))) hh
  refine ⟨R,r,e.toLayout,?_⟩
  rintro ⟨x,y⟩ a b d ⟨z,w⟩ f g h
  rcases one x (e.orig b) y (e.orig d) (cov x y (.inl a))
    z (e.orig g) w (e.orig h) (cov z w (.inl f)) with u|⟨rfl,rfl⟩
  · exact Prod.ext u.1 u.2
  exact (orient _ _ a f).elim

end Rainbow.Crown
