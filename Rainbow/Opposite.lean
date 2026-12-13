import Rainbow.Connect

/-! Comparing two different prescribed middle sets. The list count adapts
ListBound and the forbidden spoke charge adapts Connect. -/
namespace Rainbow.Crown
open Finset
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T Y Z : Finset V} {c : V → V → C} {B : Finset C} {b A h q d : ℕ} {v w : V}

lemma rectangle (H : Caps c S B b A) (sub : T ⊆ S)
    (uy : Y ⊆ T) (uz : Z ⊆ T) (L : V → Finset C) (E : V → Finset V)
    (size : ∀ y ∈ T, (L y).card ≤ q) (few : ∀ y ∈ T, (E y).card ≤ d)
    (hit : ∀ y ∈ Y, ∀ z ∈ Z, y ≠ z → z ∉ E y → y ∉ E z →
      c y z ∈ L y ∧ c y z ∈ L z) :
    Y.card*Z.card ≤ T.card*(1 + 2*d + 2*q*b) := by
  let I := T.biUnion L
  let U := fun i : C => T.filter fun y => i ∈ L y
  let P := I.biUnion fun i => pairs c (U i) {i}
  let X := T.biUnion fun y => (E y).image (Prod.mk y)
  let D := T.image fun y => (y,y)
  have listed : (∑ i ∈ I, (U i).card) ≤ T.card*q := by
    calc
      _ = ∑ y ∈ T, (I.filter fun i => i ∈ L y).card := by
        simp only [U,card_eq_sum_ones,sum_filter]
        rw [sum_comm]
      _ ≤ ∑ _y ∈ T, q := by
        apply sum_le_sum
        intro y hy
        exact (card_le_card fun _ hi => (mem_filter.mp hi).2).trans (size y hy)
      _ = _ := by simp
  have ordinary : P.card ≤ 2*b*(T.card*q) := by
    calc
      _ ≤ ∑ i ∈ I, mass c (U i) {i} := card_biUnion_le
      _ ≤ ∑ i ∈ I, 2*b*(U i).card := by
        apply sum_le_sum
        intro i _
        rcases le_total (U i).card b with h|h
        · nlinarith only [mass_le c (U i) {i}, Nat.mul_le_mul_right (U i).card h,
            Nat.zero_le (b*(U i).card)]
        · have cap := (H.sub ((filter_subset _ T).trans sub : U i ⊆ S) Subset.rfl).all i
          nlinarith only [cap,H.sq,Nat.mul_le_mul_left b h]
      _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ listed
  have exceptional : X.card ≤ T.card*d :=
    card_biUnion_le_card_mul T _ d fun y hy => card_image_le.trans (few y hy)
  have cover : Y ×ˢ Z ⊆ D ∪ (X ∪ X.image Prod.swap) ∪ P := by
    rintro ⟨y,z⟩ hyz
    obtain ⟨ay,az⟩ := mem_product.mp hyz
    have hy := uy ay
    have hz := uz az
    by_cases eq : y = z
    · subst z
      exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hy))
    by_cases yz : z ∈ E y
    · exact mem_union_left _ (mem_union_right _ (mem_union_left _
        (mem_biUnion.mpr ⟨y,hy,mem_image_of_mem _ yz⟩)))
    by_cases zy : y ∈ E z
    · have h : (z,y) ∈ X := mem_biUnion.mpr ⟨z,hz,mem_image_of_mem _ zy⟩
      exact mem_union_left _ (mem_union_right _ (mem_union_right _
        (mem_image.mpr ⟨(z,y),h,rfl⟩)))
    obtain ⟨a,e⟩ := hit y ay z az eq yz zy
    exact mem_union_right _ (mem_biUnion.mpr ⟨c y z,mem_biUnion.mpr ⟨y,hy,a⟩,
      mem_pairs.mpr ⟨mem_filter.mpr ⟨hy,a⟩,mem_filter.mpr ⟨hz,e⟩,eq,mem_singleton_self _⟩⟩)
  calc
    _ = (Y ×ˢ Z).card := (card_product _ _).symm
    _ ≤ _ := card_le_card cover
    _ ≤ T.card + (T.card*d + T.card*d) + 2*b*(T.card*q) := by
      apply (card_union_le _ _).trans
      refine Nat.add_le_add ?_ ordinary
      apply (card_union_le _ _).trans
      refine Nat.add_le_add card_image_le ?_
      exact (card_union_le _ _).trans
        (Nat.add_le_add exceptional (card_image_le.trans exceptional))
    _ = _ := by ring

lemma fee (H : Caps c S B b A) (hw : w ∈ S) (F : Finset C)
    (few : F.card ≤ h) : (nbr c S (B ∩ F) w).card ≤ h*b := by
  let g := fun i => nbr c S {i} w
  have sub : nbr c S (B ∩ F) w ⊆ (B ∩ F).biUnion g := by
    intro x hx
    obtain ⟨hs,ne,hi⟩ := mem_nbr.mp hx
    exact mem_biUnion.mpr ⟨_,hi,mem_nbr.mpr ⟨hs,ne,mem_singleton_self _⟩⟩
  apply (card_le_card sub).trans
  exact (card_biUnion_le_card_mul _ g _ (fun i hi =>
    degree_bound H.sym hw (H.small i (mem_inter.mp hi).1))).trans
    (Nat.mul_le_mul_right _ ((card_le_card inter_subset_right).trans few))


end Rainbow.Crown
