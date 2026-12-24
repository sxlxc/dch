module
public import DCH.Unified.Merger.DisjointCoreWindow.HistoricalCover
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.History
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open Overlay Historical Exchange Set Seeding GuardIndex
variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {ss us : List SiteData} {v : SpliceView} {l r : Point} {A : Inputs} {b : Bool}

theorem Flanks.enclose (cover : Flanks A b v.old) (ok : v.Valid (A.side b).toFinset T)
    (west : v.leftEnd = some l) (east : v.rightEnd = some r) :
    Rim.Covers (A.side (!b)).toFinset (A.side b).toFinset l.1 r.1 := by
  obtain ⟨x,m,y,n,lo,hi,c⟩ := cover
  exact c.weaken (le_of_not_gt (fun h => lo.not_ge ((ok.old_left_link west).2.2.2 _ m h)))
    ((ok.old_right_link east).2.2.2 _ n hi)

theorem inner_after (ok : v.Valid V T) (west : v.leftEnd = some l)
    (east : v.rightEnd = some r) {x} (old : InnerSpan (UpperChain V) x) :
    InnerSpan (UpperChain T) x := by
  have keep (q : Point) (m : q ∈ UpperChain V) (ne : q ≠ v.old) : q ∈ UpperChain T := by
    rw [←ok.before.canonical] at m
    rw [←ok.after.canonical]
    simp only [SpliceView.oldList,SpliceView.newList,List.mem_append,List.mem_singleton] at m ⊢
    tauto
  obtain ⟨⟨z,m,i⟩,w,n,j⟩ := old
  constructor
  · by_cases h : z = v.old
    · subst z
      exact ⟨l,by rw [←ok.after.canonical];simp [SpliceView.newList,west],
        (ok.old_left_link west).2.2.1.trans i⟩
    exact ⟨z,keep z m h,i⟩
  by_cases h : w = v.old
  · subst w
    exact ⟨r,by rw [←ok.after.canonical];simp [SpliceView.newList,east],
      j.trans (ok.old_right_link east).2.2.1⟩
  exact ⟨w,keep w n h,j⟩

structure Guards (P : Pair τ S V H L ss us) (v : SpliceView) (l r : Point) (T : Finset Point) where
  p : SiteEnd S V H
  q : SiteEnd S V H
  part : P.archive.Local p q
  low : l.1 ∈ Icc P.e.point.1 P.f.point.1
  high : r.1 ∈ Icc P.e.point.1 P.f.point.1
  first : Historical.Choice false P.archive.certs P.archive.equalities l.1 v.old.1 p
  last : Historical.Choice true P.archive.certs P.archive.equalities r.1 v.old.1 q
  left : p.point.1 < v.old.1
  right : v.old.1 < q.point.1
  domains : ∀ x ∈ Icc P.e.point.1 P.f.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x

theorem Pair.guards (P : Pair τ S V H L ss us) (ok : v.Valid V T)
    (west : v.leftEnd = some l) (east : v.rightEnd = some r)
    (visible : v.old ∈ upperVertices (S ∪ V : Finset Point)) (cover : Rim.Covers S V l.1 r.1) :
    Nonempty (Guards P v l r T) := by
  obtain ⟨i,j,lm,rm⟩ := cover
  have lo := (P.range (install i P.strip.front)).1.trans lm
  have hi := rm.trans (P.range (install j P.strip.front)).2
  have ll := (ok.old_left_link west).2.2.1
  have rr := (ok.old_right_link east).2.2.1
  have lr := (ll.trans rr).le
  have off := Finset.disjoint_left.mp P.strip.dis.symm (upperVertices_subset _ ok.old_vertex)
  obtain ⟨p,q,first,last,⟨part⟩⟩ := P.archive.from_exposed ok west east visible off
    P.strip.front ⟨lo,lr.trans hi⟩ ⟨lo.trans lr,hi⟩
    ⟨_,List.mem_cons_self,lo⟩ ⟨_,P.archive.last_record,hi⟩
  exact ⟨⟨p,q,part,⟨lo,lr.trans hi⟩,⟨lo.trans lr,hi⟩,first,last,first.bound ll,
    neg_lt_neg_iff.mp (last.bound (neg_lt_neg rr)),fun x m =>
    ⟨(P.strip.domains x m).1,inner_after ok west east (P.strip.domains x m).2⟩⟩⟩

end DCH.Unified.Merger.DisjointCoreWindow.History
