import Rainbow.Copies
import Rainbow.DegreeTwo

namespace Rainbow.Crown
open Finset
open scoped Classical
variable {W : Type*} [DecidableEq W] {X R Q K I : Finset W} {E D : Finset (W × W)}
  {G : W → W → Prop} {r : W → ℕ} {x y z : W}

variable {J : Type*} [Fintype J] [DecidableEq J]

noncomputable instance decidableCopies [DecidableRel G] : DecidableRel (copies (J:=J) G) :=
  fun _ _ => by unfold copies;infer_instance

omit [Fintype J] in
lemma slice_size [DecidableRel G] (U : Finset (J × W)) (i : J) (x : W) :
    (U.filter (copies G (i,x))).card =
    (((U.filter fun p => p.1 = i).image Prod.snd).filter (G x)).card := by
  let L := U.filter (copies G (i,x))
  have eq : L.image Prod.snd = ((U.filter fun p => p.1 = i).image Prod.snd).filter (G x) := by
    ext y
    constructor
    · intro e
      obtain ⟨p,hp,rfl⟩ := mem_image.mp e
      obtain ⟨u,z,g⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_image.mpr ⟨p,mem_filter.mpr ⟨u,z.symm⟩,rfl⟩,g⟩
    intro e
    obtain ⟨d,g⟩ := mem_filter.mp e
    obtain ⟨p,hp,rfl⟩ := mem_image.mp d
    obtain ⟨u,z⟩ := mem_filter.mp hp
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨u,z.symm,g⟩,rfl⟩
  rw [← eq]
  symm
  apply card_image_iff.mpr
  intro a hp b hq e
  change a ∈ L at hp
  change b ∈ L at hq
  exact Prod.ext ((mem_filter.mp hp).2.1.symm.trans (mem_filter.mp hq).2.1) e

omit [DecidableEq W] in
theorem repeat_degree [Nonempty J] [DecidableRel G] (h : DegTwo X G) :
    DegTwo (repeatSet J X) (copies G) := by
  classical
  constructor
  · intro U sub ne
    obtain ⟨⟨i,x⟩,hx⟩ := ne
    let T := (U.filter fun p => p.1 = i).image Prod.snd
    have ts : T ⊆ X := by
      intro y hy
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
      exact rep.mp (sub (mem_filter.mp hp).1)
    obtain ⟨z,hz,e⟩ := h.1 _ ts ⟨x,mem_image.mpr ⟨(i,x),mem_filter.mpr ⟨hx,rfl⟩,rfl⟩⟩
    obtain ⟨⟨j,u⟩,v,rfl⟩ := mem_image.mp hz
    obtain ⟨a,b⟩ := mem_filter.mp v
    change j=i at b
    subst j
    exact ⟨(i,u),a,(slice_size _ _ _).trans_le e⟩
  obtain ⟨T,sub,⟨x,hx⟩,u⟩ := h.2
  let i := Classical.arbitrary J
  refine ⟨repeatSet J T,fun _ a => rep.mpr (sub (rep.mp a)),⟨(i,x),rep.mpr hx⟩,?_⟩
  rintro ⟨j,y⟩ hy
  rw [slice_size]
  apply (u _ (rep.mp hy)).trans
  apply card_le_card
  intro z hz
  obtain ⟨a,b⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨mem_image.mpr ⟨(j,z),mem_filter.mpr ⟨rep.mpr a,rfl⟩,rfl⟩,b⟩

end Rainbow.Crown
