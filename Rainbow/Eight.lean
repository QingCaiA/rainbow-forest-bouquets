import Rainbow.Copies
import Rainbow.DegreeTwo

/-! The two triangle counts are two and one. The construction helpers
adapt the earlier eleven-vertex example. -/
open Finset Filter
namespace Rainbow.Crown
open Corridor

theorem forced {W : Type*} [DecidableEq W] {X Q : Finset W} {G : W → W → Prop}
    (no : ¬ Graph.HasCycle G (X \ Q)) (one : OpenAt X Q G)
    (x) (e : Hub X G x) : x ∈ Q := by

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

namespace Eight
abbrev P := Fin 8
noncomputable def tri (x y z : P) (i : ℕ) := if i=1 then y else if i=2 then z else x
noncomputable def e0 : Finset (P × P) := {(0,5)}
noncomputable def e1 := e0 ∪ ringEdges 3 (tri 0 1 2)
noncomputable def e2 := e1 ∪ ringEdges 3 (tri 0 3 4)
noncomputable def e3 := e2 ∪ ringEdges 3 (tri 5 6 7)
noncomputable def x0 : Finset P := insert 5 (insert 0 ∅)
noncomputable def x1 := x0 ∪ (range 3).image (tri 0 1 2)
noncomputable def x2 := x1 ∪ (range 3).image (tri 0 3 4)
noncomputable def x3 := x2 ∪ (range 3).image (tri 5 6 7)
def graph (x y : P) := (x,y) ∈ e3 ∨ (y,x) ∈ e3
noncomputable instance dec : DecidableRel graph := fun _ _ => by unfold graph;infer_instance
private lemma three (r : ℕ → P) (diff : r 0 ≠ r 1 ∧ r 0 ≠ r 2 ∧ r 1 ≠ r 2) :
    Set.InjOn r ↑(range 3) := by
  obtain ⟨u,v,w⟩ := diff
  intro i hi k hk e
  simp only [mem_coe,mem_range] at hi hk
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;>
      first | rfl | exact (u e).elim | exact (u e.symm).elim | exact (v e).elim |
        exact (v e.symm).elim | exact (w e).elim | exact (w e.symm).elim

private lemma new_pair (r : ℕ → P) (T : Finset P) (miss : r 1 ∉ T ∧ r 2 ∉ T) :
    ∀ i < 3, i ≠ 0 → r i ∉ T := by
  intro i hi ne
  rcases (show i=1 ∨ i=2 by omega) with rfl|rfl
  · exact miss.1
  exact miss.2


theorem build : Family univ graph ∧ e3.card = 10 := by
  have t : ForestOver (∅ : Finset P) ∅ x0 e0 :=
    (ForestOver.start.isolated (u:=0) (by simp)).leaf (by decide) (by decide)
  have a : Bouquets x0 e0 x0 e0 := .start
  have d : Bouquets x0 e0 x1 e1 := a.add (l:=3) le_rfl (tri 0 1 2) rfl
    (three _ (by decide)) (by decide) (new_pair _ _ (by decide))
  have e : Bouquets x0 e0 x2 e2 := d.add (l:=3) le_rfl (tri 0 3 4) rfl
    (three _ (by decide)) (by decide) (new_pair _ _ (by decide))
  have f : Bouquets x0 e0 x3 e3 := e.add (l:=3) le_rfl (tri 5 6 7) rfl
    (three _ (by decide)) (by decide) (new_pair _ _ (by decide))
  rw [show x3=univ by decide] at f
  exact ⟨⟨_,_,_,⟨_,_,t,f⟩,f.cyclic (by decide),.start,fun x y => by simp [graph]⟩,by decide⟩

theorem pass : Test univ graph := by
  refine ⟨{0,5},subset_univ _,?_,by unfold OpenAt;decide,by decide⟩
  let T := (univ : Finset P) \ {0,5}
  have thin : ∀ x ∈ T, (T.filter (graph x)).card ≤ 1 := by decide
  rintro ⟨l,f,v⟩
  have h := v.1
  have p := mem_range.mpr (show 0 < l by omega)
  obtain ⟨u,w,neq,_,_,sub⟩ := v.neighbors (fun _ _ e => Or.symm e) (mem_image_of_mem f p)
  have z := (card_le_card sub).trans (thin _ (v.2.2.2 0 (by omega)).1)
  rw [card_pair neq] at z
  omega

theorem needs_edge : ¬ Quiet univ graph := by
  rintro ⟨Q,_,no,op,quiet⟩
  have e : Hub univ graph 0 := ⟨1,2,3,4,by unfold Tri;decide⟩
  have h := forced no op 0 e
  have u : Tri univ graph 5 6 7 := by unfold Tri;decide
  have z := u.hit no (fun b => quiet _ h _ b (by decide))
  rcases z with b|b
  · exact (by decide : (0:P) ≠ 6) (op 5 (mem_univ _) _ h _ b (by decide) (by decide))
  exact (by decide : (0:P) ≠ 7) (op 5 (mem_univ _) _ h _ b (by decide) (by decide))

theorem counterexample (J : Type*) [Fintype J] [DecidableEq J] [Nontrivial J] :
    Top univ graph ∧ DegTwo univ graph ∧
    Screen (repeatSet J univ) (copies graph) ∧ ¬ Test (repeatSet J univ) (copies graph) ∧
    LowerScale (repeatSet J univ) (copies graph) := by
  have bad : ¬ Test (repeatSet J univ) (copies graph) := fun z => needs_edge (repeated.mp z)
  obtain ⟨Q,s,no,op,_⟩ := pass
  exact ⟨(classification build.1).1.mpr pass,degree_two build.1,
    repeat_screen ⟨Q,s,no,op⟩,bad,reject bad⟩

theorem separation (J : Type*) [Fintype J] [DecidableEq J] [Nontrivial J]
    (M : ℝ) (hm : 0 ≤ M) :
    ∀ᶠ k : ℕ in atTop, ∃ N L : ℕ,
      IsLeast {n | Graph.Universal univ graph k n} N ∧
      IsLeast {n | Graph.Universal (repeatSet J univ) (copies graph) k n} L ∧
      M*L < (N:ℝ) := by
  obtain ⟨D,hd,hit⟩ := accept build.1 pass
  filter_upwards [hit,small (counterexample J).2.2.2.2 (M*D) (by positivity)] with k a b
  obtain ⟨N,i,low,_⟩ := a
  obtain ⟨L,t,l⟩ := b
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < D)] at low
  exact ⟨N,L,i,t,lt_of_mul_lt_mul_right (by linarith only [l,low] :
    M * L * D < (N:ℝ)*D) (by positivity : (0:ℝ) ≤ D)⟩
end Eight
end Rainbow.Crown
