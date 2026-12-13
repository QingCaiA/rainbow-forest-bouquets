import Rainbow.SplitOne
import Rainbow.PacketPlan

open Finset
namespace Rainbow.Corridor
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {S T U Y Z : Finset V} {B F : Finset C}
  {h l m p q b A j : ℕ} {v w x y z : V} {f g : ℕ → V}

variable {W : Type*} [DecidableEq W] {a r : ℕ → W} {X R : Finset W}
  {D E : Finset (W × W)} {G : W → W → Prop}

/-- A cycle transversal with no two distinct members having a common
neighbour. The common neighbour may itself lie in the transversal. -/
def Screen (X : Finset W) (G : W → W → Prop) : Prop :=
  ∃ R ⊆ X, ¬ Graph.HasCycle G (X \ R) ∧
    ∀ x ∈ X, ∀ y ∈ R, ∀ z ∈ R, G x y → G x z → y = z

omit [DecidableEq C] in
lemma pullback [Fintype V] (t : TwinPartition c Y)
    (all : ∀ u, ∀ a ∈ Y, ∀ b ∈ Y, c u a = c u b)
    (emb : Graph.Copy c X G) : Screen X G := by
  obtain ⟨f,vf,ef⟩ := emb
  let R := X.filter fun x => f x ∈ Y
  have sub : R ⊆ X := filter_subset _ _
  have inside (x) (hx : x ∈ R) : f x ∈ Y := (mem_filter.mp hx).2
  have outside (x) (hx : x ∈ X \ R) : f x ∉ Y := fun a =>
    (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,a⟩)
  refine ⟨R,sub,Graph.part_acyclic vf ef sdiff_subset
    (fun x hx => mem_sdiff.mpr ⟨mem_univ _,outside x hx⟩) t.2.2,?_⟩
  intro x hx y hy z hz xy xz
  rcases ef x hx y (sub hy) xy x hx z (sub hz) xz (all _ _ (inside y hy) _ (inside z hz))
    with same|rev
  · exact same.2
  exact rev.2.trans rev.1

open ChainRate
theorem uniform {k n : ℕ} (h : Regular k) (hn : 130*rate k ≤ n)
    (e : Fin k → ℕ) (he : (∑ i, e i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧
      ∀ (W : Type*) [DecidableEq W] (X : Finset W) (G : W → W → Prop),
        Graph.Copy c X G → Screen X G := by
  obtain ⟨x,u,eq,_,_,_,p,gw,pay⟩ := plan h hn e he
  obtain ⟨c,m,Y,t,all⟩ := twins_realize h.pos eq p gw pay
  exact ⟨c,m,fun _ _ _ _ => pullback t all⟩

def Tri (X : Finset W) (G : W → W → Prop) (x y z : W) : Prop :=
  x ∈ X ∧ y ∈ X ∧ z ∈ X ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    G x y ∧ G x z ∧ G y z ∧ G z x

def Hub (X : Finset W) (G : W → W → Prop) (x : W) : Prop :=
  ∃ a b d e, Tri X G x a b ∧ Tri X G x d e ∧ a ≠ d ∧ a ≠ e ∧ b ≠ d ∧ b ≠ e

def Barrier (X : Finset W) (G : W → W → Prop) : Prop :=
  ∃ x y, Hub X G x ∧ Hub X G y ∧ x ≠ y ∧ ∃ z ∈ X, G z x ∧ G z y

lemma Tri.hit {x y z : W} (a : Tri X G x y z) (no : ¬ Graph.HasCycle G (X \ R))
    (out : x ∉ R) : y ∈ R ∨ z ∈ R := by
  by_contra! miss
  obtain ⟨u,v,w,xy,xz,yz,ab,_,bd,da⟩ := a
  let r := fun i : ℕ => if i=1 then y else if i=2 then z else x
  have cases3 (i : ℕ) (hi : i < 3) : i=0 ∨ i=1 ∨ i=2 := by omega
  apply no
  refine ⟨3,r,le_rfl,rfl,?_,?_⟩
  · intro i hi j hj eq
    rcases cases3 i (mem_range.mp hi) with rfl|rfl|rfl <;>
      rcases cases3 j (mem_range.mp hj) with rfl|rfl|rfl <;>
        first | rfl | exact (xy eq).elim | exact (xy eq.symm).elim |
          exact (xz eq).elim | exact (xz eq.symm).elim | exact (yz eq).elim | exact (yz eq.symm).elim
  intro i hi
  rcases cases3 i hi with rfl|rfl|rfl
  · exact ⟨mem_sdiff.mpr ⟨u,out⟩,ab⟩
  · exact ⟨mem_sdiff.mpr ⟨v,miss.1⟩,bd⟩
  exact ⟨mem_sdiff.mpr ⟨w,miss.2⟩,da⟩

lemma obstruct (a : Barrier X G) : ¬ Screen X G := by
  rintro ⟨R,_,no,one⟩
  have must (x) (e : Hub X G x) : x ∈ R := by
    obtain ⟨i,j,k,t,u,v,ik,it,jk,jt⟩ := e
    by_contra out
    have a := u.hit no out
    have b := v.hit no out
    obtain ⟨hx,_,_,_,_,_,xi,xj,_⟩ := u
    obtain ⟨_,_,_,_,_,_,xk,xt,_⟩ := v
    rcases a with hi|hj <;> rcases b with hk|ht
    · exact ik (one x hx _ hi _ hk xi xk)
    · exact it (one x hx _ hi _ ht xi xt)
    · exact jk (one x hx _ hj _ hk xj xk)
    exact jt (one x hx _ hj _ ht xj xt)
  obtain ⟨x,y,hx,hy,ne,z,hz,zx,zy⟩ := a
  exact ne (one z hz _ (must x hx) _ (must y hy) zx zy)

end Rainbow.Corridor
