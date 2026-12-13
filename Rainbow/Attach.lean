import Rainbow.Strip
import Rainbow.Owners

namespace Rainbow.Crown
open Finset
open scoped Classical
variable {W : Type*} [DecidableEq W] {X R Q K I : Finset W} {E D : Finset (W × W)}
  {G : W → W → Prop} {r : W → ℕ} {x y z : W}
variable {a : ℕ → W} {l i j : ℕ}

lemma attach (hl : 3 ≤ l) (cl : a l = a 0) (inj : Set.InjOn a ↑(range l))
    (root : a 0 ∈ K) (fresh : ∀ i < l, i ≠ 0 → a i ∉ X)
    (kx : K ⊆ X) (ends : ∀ e ∈ E, e.1 ∈ X ∧ e.2 ∈ X)
    (p : Record K Q X E G R r) (op : OpenAt K Q G)
    (gr : ∀ x y, Adj (ringEdges l a) x y → G x y)
    (hit : ∃ j < l, a j ∈ Q) :
    ∃ U s, Record K Q (X ∪ (range l).image a) (E ∪ ringEdges l a) G U s := by
  have pick : ∃ j < l, a j ∈ Q ∧ (a 0 ∈ Q → j=0) := by
    by_cases e : a 0 ∈ Q
    · exact ⟨0,by omega,e,fun _ => rfl⟩
    obtain ⟨j,hj,b⟩ := hit
    exact ⟨j,hj,b,fun g => (e g).elim⟩
  obtain ⟨j,jl,jq,zero⟩ := pick
  let Y := (range l).image a
  let U := insert (a j) R
  have jy : a j ∈ Y := mem_image_of_mem a (mem_range.mpr jl)
  have ax := kx root
  have old (x) (hx : x ∈ X) (u : x ∈ U) : x ∈ R := by
    rcases mem_insert.mp u with e|e
    · subst x; exact p.keep (mem_inter.mpr ⟨by rw [touch fresh hx jy];exact root,jq⟩)
    exact e
  have oq : U ⊆ Q := insert_subset jq p.orig
  obtain ⟨w,hw,top⟩ := exists_max_image X r ⟨_,ax⟩
  let k := if j=0 ∨ G (a 0) (a j) then r (a 0) else r w+1
  let s (x) := if x ∈ X then r x else k
  have same (x) (hx : x ∈ X) : s x = r x := if_pos hx
  have le : r (a 0) ≤ k := by unfold k;split;exact le_rfl;exact (top _ ax).trans (Nat.le_succ _)
  have tag : s (a j) = k := by
    by_cases e : j = 0
    · rw [same _ (by rwa [e] : a j ∈ X)]
      simp [k,e]
    exact if_neg (fresh j jl e)
  have high (x) (hx : x ∈ X) (e : r x = k) : j=0 ∨ G (a 0) (a j) := by
    by_contra n
    rw [show k = r w+1 from if_neg n] at e
    have := top x hx
    omega
  have free (x) (hx : x ∈ R) (e : r x = k) : x = a j := by
    have g := high x (p.sub hx) e
    rw [show k = r (a 0) from if_pos g] at e
    by_cases b : a 0 ∈ Q
    · rw [zero b]; exact p.inj hx (p.keep (mem_inter.mpr ⟨root,b⟩)) e
    have nz : j ≠ 0 := fun z => b (z ▸ jq)
    exact op _ root _ (p.orig hx) _ jq (p.reserved _ root b x hx e.symm) (g.resolve_left nz)
  have level (x) (hx : x ∈ Y) : s x ≤ k := by
    by_cases b : x ∈ X
    · rw [same _ b,touch fresh b hx];exact le
    exact (if_neg b : s x = k).le
  have rim (x y) (e : Adj (ringEdges l a) x y) : x ∈ Y ∧ y ∈ Y := by
    apply edge_ends _ e
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact ⟨mem_image_of_mem _ hi,ring_next cl (mem_range.mp hi)⟩
  refine ⟨U,s,⟨⟨insert_subset (mem_union_right _ jy) (p.sub.trans (subset_union_left ..)),
    ?_,?_,?_⟩,oq,p.keep.trans (subset_insert ..),?_,?_⟩⟩
  · intro x hx y hy e
    rcases mem_insert.mp hx with h|h <;> rcases mem_insert.mp hy with g|g
    · exact h.trans g.symm
    · rw [h,tag,same _ (p.sub g)] at e;exact h.trans (free y g e.symm).symm
    · rw [g,tag,same _ (p.sub h)] at e;exact (free x h e).trans g.symm
    rw [same _ (p.sub h),same _ (p.sub g)] at e
    exact p.inj h g e
  · intro x h y u e
    have out := (mem_sdiff.mp h).2
    rcases split e with b|b
    · obtain ⟨hx,hy⟩ := edge_ends ends b
      rw [same _ hx,same _ hy]
      exact p.pin _ (mem_sdiff.mpr ⟨hx,fun e => out (mem_insert_of_mem e)⟩) _ (old _ hy u) b
    obtain ⟨xy,yy⟩ := rim _ _ b
    have eq : y = a j := by
      rcases mem_insert.mp u with t|t
      · exact t
      have a0 := touch fresh (p.sub t) yy
      rw [zero (a0 ▸ p.orig t)];exact a0
    subst y
    rw [tag]
    by_cases hx : x ∈ X
    · have x0 := touch fresh hx xy
      rw [same _ hx,x0]
      exact (if_pos (Or.inr (x0 ▸ gr _ _ b) : j=0 ∨ G (a 0) (a j)) : k = _).symm
    exact if_neg hx
  · apply peel_ring hl cl inj ax fresh ends p.peel jl s same
    intro i b d y hy
    rw [show s (a i) = k from if_neg (fresh i d b.ne')]
    exact level _ hy
  · intro x hx miss y hy eq
    rw [same _ (kx hx)] at eq
    rcases mem_insert.mp hy with g|g
    · subst y
      rw [tag] at eq
      by_cases z : j=0
      · rw [z]
        have m := p.keep (mem_inter.mpr ⟨root,(z ▸ jq)⟩)
        exact p.reserved _ hx miss _ m (by simpa [k,z] using eq)
      have adj := (high x (kx hx) eq).resolve_left z
      have out : a 0 ∉ Q := fun q => z (zero q)
      rw [show k = r (a 0) from if_pos (.inr adj)] at eq
      rcases p.collision _ root out _ hx miss eq.symm with h|⟨b,bq,g⟩
      · rwa [← h]
      have t := op _ root _ (mem_inter.mp bq).2 _ jq g adj
      exact (fresh _ jl z (t ▸ kx (mem_inter.mp bq).1)).elim
    rw [same _ (p.sub g)] at eq
    exact p.reserved _ hx miss _ g eq
  intro x hx b y hy d e
  rw [same _ (kx hx),same _ (kx hy)] at e
  exact p.collision _ hx b _ hy d e

end Rainbow.Crown
