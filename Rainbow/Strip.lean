import Rainbow.Layout

/-! Cutting a private cycle at a selected point leaves one or two paths
growing out of the old graph. -/
namespace Rainbow.Crown
open Finset
open scoped Classical
variable {W : Type*} [DecidableEq W] {X R Q K I : Finset W} {E D : Finset (W × W)}
  {G : W → W → Prop} {r : W → ℕ} {x y z : W}
variable {a : ℕ → W} {l i j : ℕ}

lemma split (e : Adj (E ∪ D) x y) : Adj E x y ∨ Adj D x y := by
  rcases e with e|e <;> rcases mem_union.mp e with e|e
  · exact .inl (.inl e)
  · exact .inr (.inl e)
  · exact .inl (.inr e)
  exact .inr (.inr e)

lemma ring_local (cl : a l = a 0) (inj : Set.InjOn a ↑(range l))
    (p : 0 < i) (u : i < l) (e : Adj (ringEdges l a) (a i) x) :
    x = a (i-1) ∨ x = a (i+1) := by
  rcases e with e|e <;> obtain ⟨d,hd,e⟩ := mem_image.mp e <;>
    have b := mem_range.mp hd <;> obtain ⟨s,t⟩ := Prod.mk.inj e
  · have z := inj hd (mem_range.mpr u) s
    exact .inr (by rwa [← z,eq_comm])
  have v : d+1 ≠ l := by
    intro h
    rw [h,cl] at t
    have : 0 = i := inj (mem_range.mpr (by omega)) (mem_range.mpr u) t
    omega
  have : d+1 = i := inj (mem_range.mpr (by omega)) (mem_range.mpr u) t
  exact .inl (by rw [show i-1=d by omega];exact s.symm)

lemma touch (fresh : ∀ i < l, i ≠ 0 → a i ∉ X) (hx : x ∈ X)
    (p : x ∈ (range l).image a) : x = a 0 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp p
  exact congrArg a (Classical.byContradiction fun e => fresh i (mem_range.mp hi) e hx)

lemma strip (S : Finset W) (j : ℕ) (jl : j < l) (out : a j ∉ S)
    (ne : ∃ i, 0 < i ∧ i < l ∧ a i ∈ S) :
    ∃ i, 0 < i ∧ i < l ∧ a i ∈ S ∧ (a (i-1) ∉ S ∨ a (i+1) ∉ S) := by
  let T := (range l).filter fun i => 0 < i ∧ a i ∈ S
  by_cases h : ∃ i ∈ T, i < j
  · have hi : (T.filter (· < j)).Nonempty := by
      obtain ⟨i,b,c⟩ := h;exact ⟨i,mem_filter.mpr ⟨b,c⟩⟩
    obtain ⟨i,p,m⟩ := exists_max_image _ id hi
    obtain ⟨b,c⟩ := mem_filter.mp p
    obtain ⟨_,u,s⟩ := mem_filter.mp b
    refine ⟨i,u,by omega,s,.inr fun z => ?_⟩
    have e : i+1 ≠ j := fun e => out (e ▸ z)
    have := m (i+1) (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,z⟩,
      by omega⟩)
    simp at this
  have hn : T.Nonempty := by
    obtain ⟨i,u,b,d⟩ := ne; exact ⟨i,mem_filter.mpr ⟨mem_range.mpr b,u,d⟩⟩
  obtain ⟨i,p,m⟩ := exists_min_image _ id hn
  obtain ⟨b,u,s⟩ := mem_filter.mp p
  have w := mem_range.mp b
  have gt : j < i := lt_of_le_of_ne (le_of_not_gt fun a => h ⟨i,p,a⟩)
    (fun e => out (e.symm ▸ s))
  refine ⟨i,u,w,s,.inl fun z => ?_⟩
  have e : i-1 ≠ j := fun e => out (e ▸ z)
  have r := m (i-1) (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,z⟩)
  simp only [id] at r
  omega

lemma peel_ring (hl : 3 ≤ l) (cl : a l = a 0) (inj : Set.InjOn a ↑(range l))
    (root : a 0 ∈ X) (fresh : ∀ i < l, i ≠ 0 → a i ∉ X)
    (ends : ∀ e ∈ E, e.1 ∈ X ∧ e.2 ∈ X)
    (old : Tiny E (X \ R) r) (jl : j < l)
    (s : W → ℕ) (same : ∀ x ∈ X, s x = r x)
    (flat : ∀ i, 0 < i → i < l → ∀ y ∈ (range l).image a, s y ≤ s (a i)) :
    Tiny (E ∪ ringEdges l a) ((X ∪ (range l).image a) \ insert (a j) R) s := by
  intro T st ne
  by_cases ex : ∃ i, 0 < i ∧ i < l ∧ a i ∈ T
  · obtain ⟨i,p,u,b,d⟩ := strip T j jl (fun h =>
      (mem_sdiff.mp (st h)).2 (mem_insert_self ..)) ex
    have out := fresh _ u p.ne'
    have rim (y) (e : Adj (E ∪ ringEdges l a) (a i) y) :=
      (split e).resolve_left (fun v => out (edge_ends ends v).1)
    have loc : ∀ e ∈ ringEdges l a, e.1 ∈ (range l).image a ∧ e.2 ∈ (range l).image a := by
      intro e he
      obtain ⟨k,hk,rfl⟩ := mem_image.mp he
      exact ⟨mem_image_of_mem _ hk,ring_next cl (mem_range.mp hk)⟩
    refine ⟨_,b,?_⟩
    intro y hy e
    refine ⟨flat i p u y (edge_ends loc (rim y e)).2,?_⟩
    intro z hz f
    have g := ring_local cl inj p u (rim y e)
    have k := ring_local cl inj p u (rim z f)
    rcases d with d|d
    · exact (k.resolve_left fun h => d (h ▸ hz)).trans
        (g.resolve_left fun h => d (h ▸ hy)).symm
    exact (k.resolve_right fun h => d (h ▸ hz)).trans
      (g.resolve_right fun h => d (h ▸ hy)).symm
  have sub : T ⊆ X \ R := by
    intro x hx
    obtain ⟨g,k⟩ := mem_sdiff.mp (st hx)
    refine mem_sdiff.mpr ⟨?_,fun e => k (mem_insert_of_mem e)⟩
    rcases mem_union.mp g with g|g
    · exact g
    obtain ⟨i,hi,rfl⟩ := mem_image.mp g
    have : i = 0 := Classical.byContradiction fun e => ex ⟨i,Nat.pos_of_ne_zero e,mem_range.mp hi,hx⟩
    rwa [this]
  have loc : T ⊆ X := sub.trans sdiff_subset
  have clear (x) (hx : x ∈ T) (y) (hy : y ∈ T) (e : Adj (E ∪ ringEdges l a) x y) :
      Adj E x y := by
    apply (split e).resolve_right
    have no (x) (hx : x ∈ X) (y) (hy : y ∈ X) (h : (x,y) ∈ ringEdges l a) : False := by
      obtain ⟨i,hi,g⟩ := mem_image.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
      by_cases q : i = 0
      · subst i;exact fresh 1 (by omega) (by decide) hy
      exact fresh i (mem_range.mp hi) q hx
    exact fun e => e.elim (no _ (loc hx) _ (loc hy)) (no _ (loc hy) _ (loc hx))
  obtain ⟨x,hx,b⟩ := old _ sub ne
  refine ⟨x,hx,fun y hy e => ?_⟩
  obtain ⟨w,k⟩ := b _ hy (clear _ hx _ hy e)
  rw [same _ (loc hy),same _ (loc hx)]
  exact ⟨w,fun z hz f => k z hz (clear _ hx _ hz f)⟩

end Rainbow.Crown
