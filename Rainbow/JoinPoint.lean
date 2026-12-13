import Rainbow.Layout
import Rainbow.Tiers

namespace Rainbow.Crown
open Finset
open scoped Classical
variable {W : Type*} [DecidableEq W] {X R Q K I : Finset W} {E D : Finset (W × W)}
  {G : W → W → Prop} {r : W → ℕ} {x y z : W}
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
    {c : V → V → C} {f : W → V} {t : ℕ → V} {P : ℕ → ℕ → Finset V}
    {S : Finset V} {h d m : ℕ}

def Valid (c : V → V → C) (f : W → V) (E : Finset (W × W)) (I : Finset W) : Prop :=
  ∀ e ∈ E, e.1 ∈ I → e.2 ∈ I → ∀ a ∈ E, a.1 ∈ I → a.2 ∈ I →
    tint c f e = tint c f a → e = a

def UniqueAt (c : V → V → C) (f : W → V) (E : Finset (W × W)) (I : Finset W)
    (x : W) (p : V) :=
  (∀ y ∈ I, Adj E x y → c (f y) p ∉ E.image (tint c f)) ∧
  ∀ y ∈ I, Adj E x y → ∀ z ∈ I, Adj E x z → c (f y) p = c (f z) p → y = z

omit [DecidableEq V] in
lemma preserve (sc : ∀ i j, c i j = c j i) (ori : Graph.Oriented E)
    (valid : Valid c f E I) {p : V} (fresh : UniqueAt c f E I x p)
    {g : W → V} (same : ∀ z ∈ I, g z = f z) (atx : g x = p) :
    Valid c g E (insert x I) := by
  have cases (e) (he : e ∈ E) (a : e.1 ∈ insert x I) (b : e.2 ∈ insert x I) :
      (e.1 ∈ I ∧ e.2 ∈ I ∧ tint c g e = tint c f e) ∨
      ∃ y ∈ I, Adj E x y ∧ (e = (x,y) ∨ e = (y,x)) ∧ tint c g e = c (f y) p := by
    obtain ⟨i,j⟩ := e
    change i ∈ insert x I at a
    change j ∈ insert x I at b
    rcases mem_insert.mp a with rfl|aa <;> rcases mem_insert.mp b with rfl|bb
    · exact (ori _ _ he he).elim
    · exact .inr ⟨j,bb,.inl he,.inl rfl,by simp only [tint,atx,same _ bb];exact sc _ _⟩
    · exact .inr ⟨i,aa,.inr he,.inr rfl,by simp only [tint,atx,same _ aa]⟩
    exact .inl ⟨aa,bb,by simp only [tint,same _ aa,same _ bb]⟩
  intro e he a b k hk d u eq
  rcases cases _ he a b with ⟨a,b,l⟩|⟨y,hy,xy,ey,l⟩ <;>
    rcases cases _ hk d u with ⟨d,u,j⟩|⟨z,hz,xz,kz,j⟩
  · exact valid _ he a b _ hk d u (l.symm.trans (eq.trans j))
  · exact (fresh.1 z hz xz (mem_image.mpr ⟨e,he,l.symm.trans (eq.trans j)⟩)).elim
  · exact (fresh.1 y hy xy (mem_image.mpr ⟨k,hk,j.symm.trans (eq.symm.trans l)⟩)).elim
  have w := fresh.2 y hy xy z hz xz (l.symm.trans (eq.trans j))
  subst z
  rcases ey with rfl|rfl <;> rcases kz with rfl|rfl
  · rfl
  · exact (ori _ _ he hk).elim
  · exact (ori _ _ he hk).elim
  rfl

lemma choose_point (tower : Tiers c S h m t P) (cfg : Layout X E R r)
    (bound : ∀ u ∈ X, r u < m) (hx : x ∈ X \ R) (dh : d < h)
    (mem : ∀ y ∈ I, y ∈ R → f y = t (r y))
    (sized : I.card ≤ h) (few : E.card ≤ h)
    (parent : ∀ y ∈ I, y ∉ R → Adj E x y →
      r y ≤ r x ∧ f y ∈ P (r y) (d+1) ∧
        ∀ z ∈ I, z ∉ R → Adj E x z → z = y) :
    ∃ p ∈ P (r x) d, p ∉ I.image f ∧ UniqueAt c f E I x p := by
  let U := I.image f
  let F := E.image (tint c f)
  have hu : U.card ≤ h := card_image_le.trans sized
  have hf : F.card ≤ h := card_image_le.trans few
  have ix := bound _ (mem_sdiff.mp hx).1
  have anchor (y) (hy : y ∈ I) (b : y ∈ R) (ey : Adj E x y) :
      f y = t (r x) := (mem y hy b).trans (congrArg _ (cfg.pin _ hx _ b ey).symm)
  have one (y) (hy : y ∈ R) (u : Adj E x y) (z) (hz : z ∈ R) (v : Adj E x z) :
      y = z := cfg.inj hy hz ((cfg.pin _ hx _ hy u).symm.trans (cfg.pin _ hx _ hz v))
  by_cases e : ∃ y ∈ I, y ∉ R ∧ Adj E x y
  · obtain ⟨y,hy,ny,u⟩ := e
    obtain ⟨le,a,s⟩ := parent _ hy ny u
    obtain ⟨p,hp,out,k,l,n⟩ := tower.step _ _ le ix d dh _ a U F hu hf
    have cases (z) (hz : z ∈ I) (v : Adj E x z) :
        z = y ∨ (z ∈ R ∧ f z = t (r x)) := by
      by_cases g : z ∈ R
      · exact .inr ⟨g,anchor _ hz g v⟩
      exact .inl (s _ hz g v)
    refine ⟨p,hp,out,?_,?_⟩
    · intro z hz v
      rcases cases _ hz v with rfl|⟨_,g⟩
      · exact k
      rw [g];exact l
    intro z hz v w hw b eq
    rcases cases _ hz v with ez|⟨zz,ez⟩ <;> rcases cases _ hw b with ew|⟨ww,ew⟩
    · exact ez.trans ew.symm
    · rw [ez,ew] at eq;exact (n eq).elim
    · rw [ez,ew] at eq;exact (n eq.symm).elim
    exact one _ zz v _ ww b
  have all (y) (hy : y ∈ I) (ey : Adj E x y) : y ∈ R :=
    Classical.byContradiction fun ny => e ⟨y,hy,ny,ey⟩
  obtain ⟨p,hp,out,k⟩ := tower.start _ ix U F hu hf
  refine ⟨p,tower.down _ ix dh.le hp,out,?_,fun y hy u z hz v _ =>
    one _ (all _ hy u) u _ (all _ hz v) v⟩
  intro y hy u
  rw [anchor _ hy (all _ hy u) u];exact k

end Rainbow.Crown
