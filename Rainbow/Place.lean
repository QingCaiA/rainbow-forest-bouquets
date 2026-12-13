import Rainbow.JoinPoint
import Rainbow.Fringe

namespace Rainbow.Crown
open Finset
open scoped Classical
variable {W : Type*} [DecidableEq W] {X R Q K I : Finset W} {E D : Finset (W × W)}
  {G : W → W → Prop} {r : W → ℕ} {x y z : W}
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
    {c : V → V → C} {f : W → V} {t : ℕ → V} {P : ℕ → ℕ → Finset V}
    {S : Finset V} {h d m : ℕ}

lemma place_part (tower : Tiers c S h m t P) (sc : ∀ i j, c i j = c j i)
    (ori : Graph.Oriented E) (cfg : Layout X E R r) (one : UniqueEdge E R)
    (bound : ∀ u ∈ X, r u < m) (size : X.card ≤ h) (few : E.card ≤ h)
    (sub : I ⊆ X \ R) (room : d+I.card ≤ h) :
    ∃ f : W → V, (∀ x ∈ R, f x = t (r x)) ∧
      (∀ x ∈ I, f x ∈ P (r x) d) ∧ Set.InjOn f ↑(R ∪ I) ∧ Valid c f E (R ∪ I) := by
  induction I using Finset.strongInductionOn generalizing d with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|ne
    · rw [union_empty]
      exact ⟨t ∘ r,fun _ _ => rfl,by simp,
        fun x hx y hy e => cfg.inj hx hy
          (tower.inj _ (bound _ (cfg.sub hx)) _ (bound _ (cfg.sub hy)) e),
        fun e he i j a ha u w _ => one e he i j a ha u w⟩
    obtain ⟨x,hx,leaf⟩ := cfg.peel I sub ne
    let J := I.erase x
    have js : J ⊆ I := erase_subset ..
    have card : J.card + 1 = I.card := card_erase_add_one hx
    obtain ⟨f,atR,atJ,inj,ok⟩ := ih J (erase_ssubset hx) (js.trans sub) (d:=d+1) (by omega)
    have xs := sub hx
    have sub' : R ∪ J ⊆ X := union_subset cfg.sub ((js.trans sub).trans sdiff_subset)
    have jmem (y) (hy : y ∈ R ∪ J) (out : y ∉ R) : y ∈ J :=
      (mem_union.mp hy).resolve_left out
    have lifted (y) (hy : y ∈ R ∪ J) (out : y ∉ R) := js (jmem _ hy out)
    obtain ⟨p,hp,free,hit⟩ := choose_point tower cfg bound xs (show d < h by omega)
      (fun y (_ : y ∈ R ∪ J) a => atR _ a) ((card_le_card sub').trans size) few
      (fun y hy out u => ⟨(leaf _ (lifted _ hy out) u).1,atJ y (jmem _ hy out),
        fun _ hz o v => (leaf _ (lifted _ hy out) u).2 _ (lifted _ hz o) v⟩)
    let g := Function.update f x p
    have fresh : x ∉ R ∪ J := fun e => (mem_union.mp e).elim (mem_sdiff.mp xs).2
      (fun j => (mem_erase.mp j).1 rfl)
    have same (y) (hy : y ∈ R ∪ J) : g y = f y := Function.update_of_ne
      (show y ≠ x from fun e => fresh (e ▸ hy)) _ _
    have read : g x = p := Function.update_self ..
    have eq : R ∪ I = insert x (R ∪ J) := by rw [← union_insert,insert_erase hx]
    rw [eq]
    refine ⟨g,fun y hy => (same y (mem_union_left _ hy)).trans (atR y hy),?_,?_,
      preserve sc ori ok hit same read⟩
    · intro y hy
      by_cases e : y = x
      · rwa [e,read]
      have k : y ∈ J := mem_erase.mpr ⟨e,hy⟩
      rw [same _ (mem_union_right _ k)]
      exact tower.down _ (bound _ (mem_sdiff.mp (sub hy)).1) (Nat.le_succ _) (atJ _ k)
    intro i hi j hj e
    rcases mem_insert.mp hi with a|a <;> rcases mem_insert.mp hj with b|b
    · exact a.trans b.symm
    · rw [a,read,same _ b] at e;exact (free (mem_image.mpr ⟨_,b,e.symm⟩)).elim
    · rw [b,read,same _ a] at e;exact (free (mem_image.mpr ⟨_,a,e⟩)).elim
    rw [same _ a,same _ b] at e
    exact inj a b e

theorem place (tower : Tiers c S h m t P) (sc : ∀ i j, c i j = c j i)
    (ori : Graph.Oriented E) (cfg : Layout X E R r) (one : UniqueEdge E R)
    (bound : ∀ u ∈ X, r u < m) (size : X.card ≤ h) (few : E.card ≤ h)
    (ends : ∀ e ∈ E, e.1 ∈ X ∧ e.2 ∈ X) : Placed c S X E := by
  obtain ⟨f,a,b,inj,ok⟩ := place_part tower sc ori cfg one bound size few
    (Subset.refl (X \ R)) (d:=0) (by simpa using (card_le_card
      (sdiff_subset : X \ R ⊆ X)).trans size)
  rw [union_sdiff_of_subset cfg.sub] at inj ok
  refine ⟨f,?_,inj,fun e he g hg => ok e he (ends _ he).1 (ends _ he).2 g hg
    (ends _ hg).1 (ends _ hg).2⟩
  intro x hx
  by_cases h : x ∈ R
  · rw [a _ h];exact tower.inside _ (bound _ hx)
  exact tower.loc _ (bound _ hx) (b x (mem_sdiff.mpr ⟨hx,h⟩))

end Rainbow.Crown
