module

public import DCH.Merger.BlankClosure
import Mathlib.Tactic

/-! All replacement vertices receive the same bit and no shortcut is retired. The unknown owner never has to be recovered at run time. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay SpliceView ApplyShortcuts CreateShortcuts
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace SourceFace
variable {l r p q : Point} {v : SpliceView} {x : ℝ} {V : Finset Point} {old : List CutGuard}
  {g : CutGuard} {k : Shortcut}

namespace Blank
variable (edit : Blank v V T H old l r)
include edit

theorem chain : ClippedChain T H=ClippedChain V H := by
  unfold ClippedChain
  rw [edit.clipped]

theorem discretized : UpperChain (discretize T H)=UpperChain (discretize V H) := by
  have eq : vertexFinset (discretize T H)=vertexFinset (discretize V H) := by
    ext x
    simp only [mem_vertexFinset,upperVertices,discretize_exact,edit.clipped]
  unfold UpperChain
  rw [eq]

theorem all_above (m : g∈old) (lo : g.lo<l.1) (hi : r.1<g.hi)
    (fresh : p∈v.fresh) : g.cut.height p.1<p.2 := by
  have pos := edit.valid.fresh_column _ fresh
  have vert := (edit.valid.after.vertices p).mp (by simp [newList,fresh])
  exact inside_cut edit.extents m vert
    ⟨lo.trans (pos.1 l edit.left),(pos.2 r edit.right).trans hi⟩

theorem marked (m : g∈old) (lo : g.lo<l.1) (hi : r.1<g.hi) (fresh : p∈v.fresh) :
    (MarkedVertex.mk p (some g.cut)).Valid H := by
  have pos := edit.valid.fresh_column _ fresh
  have vert := (edit.valid.after.vertices p).mp (by simp [newList,fresh])
  intro k
  change some g.cut=some k ↔ k∈H ∧ k.height p.1<p.2
  constructor
  · intro eq
    obtain rfl := Option.some.inj eq
    exact ⟨(edit.index.members _).mpr ⟨g,m,rfl⟩,edit.all_above m lo hi fresh⟩
  rintro ⟨hk,active⟩
  obtain ⟨u,hu,rfl⟩ := (edit.index.members _).mp hk
  have col := owner_range edit.extents hu vert active
  rcases ordered_alternatives edit.index.order m hu with eq|b|b
  · rw [eq]
  · exact (b.not_ge (col.1.trans ((pos.2 r edit.right).trans hi).le)).elim
  · exact (b.not_ge ((lo.trans (pos.1 l edit.left)).le.trans col.2)).elim

theorem active (k : Shortcut) (mem : k∈H) (live : k.effective V) : k.effective T := by
  obtain ⟨q,vert,above⟩ := live
  by_cases same : q=v.old
  · subst q
    obtain ⟨g,m,lo,hi⟩ := edit.owner
    obtain ⟨u,hu,rfl⟩ := (edit.index.members _).mp mem
    have col := owner_range edit.index hu vert above
    rcases ordered_alternatives edit.index.order m hu with eq|b|b
    · rw [←eq]
      exact ⟨l,(edit.valid.anchor_present (.inl edit.left)).2,(edit.high m lo hi).1⟩
    · exact (b.not_ge (col.1.trans (edit.bounds.2.trans hi).le)).elim
    · exact (b.not_ge ((lo.trans edit.bounds.1).le.trans col.2)).elim
  have oldmem := (edit.valid.before.vertices q).mpr vert
  refine ⟨q,(edit.valid.after.vertices q).mp ?_,above⟩
  simp only [oldList,newList,List.mem_append,List.mem_singleton,same] at oldmem ⊢
  tauto

/-- The blank branch marks each fresh shell with a single write while traversing the list. -/
def mark : List Point → List (Point × Bool) × ℕ
  | [] => ([],1)
  | p::ps =>
    let out := mark ps
    ((p,true)::out.1,out.2+3)

omit edit in
theorem mark_spec (xs : List Point) :
    (mark xs).1=xs.map (fun p => (p,true)) ∧ (mark xs).2=3*xs.length+1 := by
  induction xs with
  | nil => simp [mark]
  | cons p ps ih =>
    simp only [mark,ih.1,ih.2,List.map_cons,List.length_cons]
    exact ⟨trivial,by omega⟩

theorem bits :
    ∃g∈old,∀e∈(mark v.fresh).1,e.2=true ∧ (MarkedVertex.mk e.1 (some g.cut)).Valid H := by
  obtain ⟨g,m,lo,hi⟩ := edit.owner
  refine ⟨g,m,?_⟩
  rw [(mark_spec _).1]
  rintro _ h
  obtain ⟨q,pq,rfl⟩ := List.mem_map.mp h
  exact ⟨rfl,edit.marked m lo hi pq⟩

end Blank

end SourceFace

end DCH.Merger
