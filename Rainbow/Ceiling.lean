import Rainbow.Criterion
import Rainbow.Block

/-! The same monochromatic part pays for the entire target. -/
namespace Rainbow.Crown
open Finset
open scoped Classical
variable {W : Type*} [DecidableEq W] {X R Q K I : Finset W} {E D : Finset (W × W)}
  {G : W → W → Prop} {r : W → ℕ} {x y z : W}
open Filter ChainRate
variable {k n : ℕ}

/-- Arbitrary positive comparison constants, with the original least start. -/
def Top (X : Finset W) (G : W → W → Prop) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
    IsLeast {n | Graph.Universal X G k n} N ∧ a*scale k ≤ N ∧ (N:ℝ) ≤ b*scale k

def LowerScale (X : Finset W) (G : W → W → Prop) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∃ N : ℕ, IsLeast {n | Graph.Universal X G k n} N ∧
    (N:ℝ) ≤ 131*rate k

theorem necessary_realization (h : Regular k) (hn : 130*rate k ≤ n)
    (e : Fin k → ℕ) (he : (∑ i, e i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧
      ∀ (W : Type*) [DecidableEq W] (X : Finset W) (G : W → W → Prop),
        Graph.Copy c X G → Test X G := by
  obtain ⟨x,u,eq,_,_,_,p,gw,pay⟩ := plan h hn e he
  obtain ⟨c,m,Y,t,all⟩ := twins_realize h.pos eq p gw pay
  refine ⟨c,m,?_⟩
  rintro W _ X G ⟨f,vf,ef⟩
  let Q := X.filter fun x => f x ∈ Y
  have sub : Q ⊆ X := filter_subset _ _
  have loc (x) (hx : x ∈ Q) : f x ∈ Y := (mem_filter.mp hx).2
  have out (x) (hx : x ∈ X \ Q) : f x ∉ Y := fun a =>
    (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,a⟩)
  refine ⟨Q,sub,Graph.part_acyclic vf ef sdiff_subset
    (fun x hx => mem_sdiff.mpr ⟨mem_univ _,out x hx⟩) t.2.2,?_,?_⟩
  · intro x hx y hy z hz xy xz
    rcases ef _ hx _ (sub hy) xy _ hx _ (sub hz) xz (all _ _ (loc y hy) _ (loc z hz))
      with same|rev
    · exact same.2
    exact rev.2.trans rev.1
  intro x hx y hy a z hz w hw b
  apply ef _ (sub hx) _ (sub hy) a _ (sub hz) _ (sub hw) b
  exact (all _ _ (loc y hy) _ (loc w hw)).trans ((m.1 _ _).trans
    ((all _ _ (loc x hx) _ (loc z hz)).trans (m.1 _ _)))

theorem reject (bad : ¬ Test X G) : LowerScale X G := by
  filter_upwards [regular] with k h
  have up : Graph.Universal X G k ⌈130*rate k⌉₊ := by
    intro n hn w hw
    obtain ⟨c,m,t⟩ := necessary_realization h ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) w hw
    exact ⟨c,m.1,m.2,fun cp => bad (t W X G cp)⟩
  have ex : ∃ N : ℕ, Graph.Universal X G k N := ⟨_,up⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_⟩
  have hn : (Nat.find ex : ℝ) ≤ ↑⌈130*rate k⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex up)
  have hr := h.one
  linarith only [hn,hr,Nat.ceil_lt_add_one (by linarith : 0 ≤ 130*rate k)]

omit [DecidableEq W] in
theorem small (low : LowerScale X G) (M : ℝ) (hm : 0 ≤ M) :
    ∀ᶠ k : ℕ in atTop, ∃ N : ℕ, IsLeast {n | Graph.Universal X G k n} N ∧
      M*N < scale k := by
  have logs : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [regular,low,logs.eventually (eventually_ge_atTop ((M*131+1)^2))]
    with k h z log
  obtain ⟨N,i,u⟩ := z
  have lpos : 0 < Real.log k := by linarith only [h.lower]
  have eq : scale k ^ 2 = rate k ^ 2 * unit k := by
    rw [scale,Real.sq_sqrt (by positivity),div_eq_iff lpos.ne',rate]
    linarith only [congrArg (fun x => (k:ℝ)^2*x) h.eq]
  have le : (M*131+1)*rate k ≤ scale k := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (show 0 ≤ scale k from Real.sqrt_nonneg _)
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_left (log.trans h.upper) (sq_nonneg (rate k))]
  exact ⟨N,i,by linarith only [mul_le_mul_of_nonneg_left u hm,le,h.one]⟩

omit [DecidableEq W] in
theorem exclusive (low : LowerScale X G) : ¬ Top X G := by
  rintro ⟨a,_,ha,_,b⟩
  obtain ⟨k,⟨N,l,z,_⟩,⟨P,t,d⟩⟩ := (b.and (small low (1/a) (by positivity))).exists
  have := l.unique t
  subst P
  rw [one_div,inv_mul_lt_iff₀ ha] at d
  exact (not_lt_of_ge z d)

theorem necessary (huge : Top X G) : Test X G :=
  Classical.byContradiction fun bad => exclusive (reject bad) huge

end Rainbow.Crown
