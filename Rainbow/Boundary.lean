import Rainbow.Ceiling
import Rainbow.ForcingTree

namespace Rainbow.Crown
open Finset
open scoped Classical
variable {W : Type*} [DecidableEq W] {X R Q K I : Finset W} {E D : Finset (W × W)}
  {G : W → W → Prop} {r : W → ℕ} {x y z : W}
open Filter
variable {L : Finset W} {F : Finset (W × W)}

/-- A forest with at least one private cycle, then arbitrary forest extensions. -/
def Family (L : Finset W) (G : W → W → Prop) : Prop :=
  ∃ X E F, Orchards X E ∧ Cyclic X E ∧ ForestOver X E L F ∧ Graph.Covers G L F

lemma extend_cycle (t : ForestOver X E L F) (cy : Cyclic X E) : Cyclic L F := by
  obtain ⟨l,z,hl,cl,i,u⟩ := cy
  exact ⟨l,z,hl,cl,i,fun j hj => ⟨t.mono.1 (u j hj).1,t.mono.2 (u j hj).2⟩⟩

def Sharp (X : Finset W) (G : W → W → Prop) : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
    IsLeast {n | Graph.Universal X G k n} N ∧ scale k / D < N ∧ (N:ℝ) ≤ 801*scale k

theorem positive (o : Orchards X E) (cert : Ordered X E) (cy : Cyclic X E)
    (t : ForestOver X E L F) (cov : Graph.Covers G L F) : Sharp L G := by
  classical
  obtain ⟨R,r,cfg,one⟩ := cert
  let m := (X.image r).sup id + 1
  have bnd (x) (hx : x ∈ X) : r x < m :=
    Nat.lt_succ_of_le (le_sup (f:=id) (mem_image_of_mem r hx))
  let h := 2*L.card + 3 + 2^m
  have pow := Nat.zero_le (2^m)
  obtain ⟨D,hd,hit⟩ := joint m h (by unfold h;omega) (by unfold h;omega)
  obtain ⟨few,ends,ori⟩ := raw o
  unfold Sharp
  simp_rw [Graph.universal_iff cov (t.orient few ends ori)]
  refine ⟨D,hd,?_⟩
  filter_upwards [cyclic_upper (extend_cycle t cy),hit,
    scale_large.eventually (eventually_ge_atTop 1)] with k up hl hs
  have ex : ∃ N : ℕ, Universal L F k N := ⟨_,up⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_,?_⟩
  · apply (Nat.floor_lt (by positivity)).mp
    by_contra! low
    obtain ⟨w,ws,_,force⟩ := hl
    obtain ⟨c,sym,eq,free⟩ := Nat.find_spec ex _ low w ws
    exact free (force c ⟨sym,eq⟩ W X L E F ⟨o,R,r,cfg,one,bnd⟩ t (by unfold h;omega))
  have hn : (Nat.find ex : ℝ) ≤ ↑⌈800 * scale k⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex up)
  have z := Nat.ceil_lt_add_one (by positivity : 0 ≤ 800 * scale k)
  linarith only [hn,z,hs]

theorem accept (family : Family L G) (cut : Test L G) : Sharp L G := by
  obtain ⟨X,E,F,o,cy,t,cov⟩ := family
  apply positive o _ cy t cov
  apply compile_test o t.mono.1 _ cut
  intro x y e
  exact ((cov x y).mp (e.imp (@t.mono.2 _) (@t.mono.2 _))).2.2

omit [DecidableEq W] in
lemma top_of_sharp (sh : Sharp X G) : Top X G := by
  obtain ⟨D,p,w⟩ := sh
  refine ⟨1/D,801,by positivity,by norm_num,?_⟩
  filter_upwards [w] with k z
  obtain ⟨N,i,l,u⟩ := z
  exact ⟨N,i,by rw [one_div,inv_mul_eq_div];exact l.le,u⟩

theorem classification (family : Family L G) :
    (Top L G ↔ Test L G) ∧ (Sharp L G ↔ Test L G) ∧
    (LowerScale L G ↔ ¬ Test L G) := by
  have pos := accept family
  exact ⟨⟨necessary,fun t => top_of_sharp (pos t)⟩,
    ⟨fun s => necessary (top_of_sharp s),pos⟩,
    ⟨fun low a => exclusive low (top_of_sharp (pos a)),reject⟩⟩

end Rainbow.Crown
