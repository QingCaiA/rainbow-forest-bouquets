import Rainbow.Roots
import Rainbow.Simultaneous

/-! Adapted from the root dichotomy in rainbow-cactus-order, with the
separate small-colour cap interface used in rainbow-cycle-corridors. -/
open Finset
namespace Rainbow.Crown
open Layer
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T : Finset V} {B : Finset C} {b A h d : ℕ} {c : V → V → C}

noncomputable def roomRate (h d : ℕ) := quadratic (rootRate h) + 2*(5*h*h+2)*d + 2*h + 4

def Excess (c : V → V → C) (S : Finset V) (B : Finset C) (h d b A : ℕ) : Prop :=
  (roomRate h d : ℝ)*b^2 + (logarithmic (rootRate h) : ℝ)*A*(1+Real.log S.card)
    < mass c S B

/-- Either there are enough roots to grow a forest among them, or more
than h of them have large small-colour neighbourhoods in the host. -/
theorem root_choice (H : Caps c S B b A) (hh : 3 ≤ h) (ha : b ≤ A)
    (ns : S.card^2 ≤ b^3) (big : Excess c S B h d b A) :
    (5*h*h+2)*b < (abundant c S h).card ∨
    h < ((abundant c S h).filter fun v => d*b < (nbr c S B v).card).card := by
  let T := abundant c S h
  let U := T.filter fun v => d*b < (nbr c S B v).card
  let X := S \ T
  have ts : T ⊆ S := fun _ a => (mem_abundant.mp a).1
  have xs : X ⊆ S := sdiff_subset
  have no (v) (hv : v ∈ X) (p : RootSupply c X v h) : False :=
    (mem_sdiff.mp hv).2 (mem_abundant.mpr ⟨xs hv,supply_mono p xs⟩)
  have nx : X.card^2 ≤ b^3 := (Nat.pow_le_pow_left (card_le_card xs) _).trans ns
  have norm : S.card ≤ b^2 := by
    have le : S.card^2 ≤ (b^2)^2 := ns.trans (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right H.pos (by decide))
    by_contra! e
    exact (not_lt_of_ge le) (Nat.pow_lt_pow_left e (by decide))
  have cost := no_roots (H.sub xs Subset.rfl) hh no ha (H.sub xs Subset.rfl).small
    ((card_le_card xs).trans norm) (by linarith only [Nat.mul_le_mul_right b nx])
  by_contra! small
  have nT : T.card ≤ (5*h*h+2)*b := small.1
  have nU : U.card ≤ h := small.2
  have bound : (∑ v ∈ T, (nbr c S B v).card) ≤ (5*h*h+2)*b*(d*b) + h*b^2 := by
    calc
      _ ≤ ∑ v ∈ T, (d*b + if d*b < (nbr c S B v).card then b^2 else 0) := by
        apply sum_le_sum
        intro v _
        have z := (card_filter_le S (fun y => v ≠ y ∧ c v y ∈ B)).trans norm
        unfold nbr
        split <;> omega
      _ = T.card*(d*b) + U.card*b^2 := by
        rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ nT) (Nat.mul_le_mul_right _ nU)
  have drop := mass_drop H.sym B xs
  have dif : S \ X = T := by
    ext x
    simp only [X,mem_sdiff]
    exact ⟨fun p => by by_contra a;exact p.2 ⟨p.1,a⟩,fun a => ⟨ts a,fun p => p.2 a⟩⟩
  rw [dif] at drop
  have paid : (mass c S B : ℝ) ≤ mass c X B +
      2*((5*(h:ℝ)*h+2)*b*(d*b) + h*b^2) := by
    exact_mod_cast drop.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _)
  have logs := mul_le_mul_of_nonneg_left (logCard_mono xs)
    (by positivity : (0:ℝ) ≤ (logarithmic (rootRate h) : ℝ)*A)
  unfold Excess roomRate at big
  push_cast at big
  linarith only [cost,paid,logs,big,sq_nonneg (b:ℝ)]

end Rainbow.Crown
