import Rainbow.Bouquet

/-! A finite certificate for the concentrated case. -/
namespace Rainbow.Crown
open Finset
open scoped Classical
variable {W : Type*} [DecidableEq W] {X R Q K I : Finset W} {E D : Finset (W × W)}
  {G : W → W → Prop} {r : W → ℕ} {x y z : W}

def Adj (E : Finset (W × W)) (x y : W) : Prop := (x,y) ∈ E ∨ (y,x) ∈ E

omit [DecidableEq W] in
lemma flip (e : Adj E x y) : Adj E y x := e.symm

def Tiny (E : Finset (W × W)) (X : Finset W) (r : W → ℕ) : Prop :=
  ∀ T ⊆ X, T.Nonempty → ∃ x ∈ T, ∀ y ∈ T, Adj E x y →
    r y ≤ r x ∧ ∀ z ∈ T, Adj E x z → z = y

structure Layout (X : Finset W) (E : Finset (W × W)) (R : Finset W)
    (r : W → ℕ) : Prop where
  sub : R ⊆ X
  inj : Set.InjOn r ↑R
  pin : ∀ x ∈ X \ R, ∀ y ∈ R, Adj E x y → r x = r y
  peel : Tiny E (X \ R) r

def UniqueEdge (E : Finset (W × W)) (R : Finset W) : Prop :=
  ∀ e ∈ E, e.1 ∈ R → e.2 ∈ R → ∀ d ∈ E, d.1 ∈ R → d.2 ∈ R → e = d

def Ordered (X : Finset W) (E : Finset (W × W)) : Prop :=
  ∃ R r, Layout X E R r ∧ UniqueEdge E R

def Orchards (X : Finset W) (E : Finset (W × W)) : Prop :=
  ∃ K D, ForestOver ∅ ∅ K D ∧ Bouquets K D X E

lemma raw (o : Orchards X E) : E.card ≤ 2*X.card ∧
    (∀ e ∈ E, e.1 ∈ X ∧ e.2 ∈ X) ∧ Graph.Oriented E := by
  obtain ⟨K,D,t,p⟩ := o
  obtain ⟨b,e⟩ := t.info .empty
  have u : D.card ≤ 2*K.card := by omega
  exact ⟨(p.info u e).1,(p.info u e).2,p.oriented u e (Graph.oriented ⟨_,_,.empty,t⟩)⟩

omit [DecidableEq W] in
lemma edge_ends (ends : ∀ e ∈ E, e.1 ∈ X ∧ e.2 ∈ X) (e : Adj E x y) :
    x ∈ X ∧ y ∈ X := e.elim (fun a => ends _ a) (fun a => (ends _ a).symm)

/-- A rooted forest has depth increasing by one on each arc, with at
most one arc entering each vertex. -/
lemma depth (t : ForestOver ∅ ∅ K D) :
    ∃ d : W → ℕ, (∀ x y, (x,y) ∈ D → d y = d x + 1) ∧
      ∀ x y z, (x,z) ∈ D → (y,z) ∈ D → x = y := by
  induction t with
  | start => exact ⟨fun _ => 0,by simp,by simp⟩
  | isolated _ _ ih => exact ih
  | @leaf K D t x u hx hu ih =>
    obtain ⟨d,e,p⟩ := ih
    have ends := (t.info .empty).2
    have ne (v) (a : v ∈ K) : v ≠ u := fun g => hu (g ▸ a)
    refine ⟨Function.update d u (d x+1),?_,?_⟩
    · intro i j z
      rcases mem_insert.mp z with eq|b
      · cases Prod.mk.inj eq with
        | intro a b => rw [a,b,Function.update_self,Function.update_of_ne (ne x hx)]
      rw [Function.update_of_ne (ne _ (ends _ b).2),Function.update_of_ne (ne _ (ends _ b).1)]
      exact e i j b
    intro i j k a b
    rcases mem_insert.mp a with a|a <;> rcases mem_insert.mp b with b|b
    · exact (Prod.mk.inj a).1.trans (Prod.mk.inj b).1.symm
    · exact (ne _ (ends _ b).2 (Prod.mk.inj a).2).elim
    · exact (ne _ (ends _ a).2 (Prod.mk.inj b).2).elim
    exact p i j k a b

end Rainbow.Crown
