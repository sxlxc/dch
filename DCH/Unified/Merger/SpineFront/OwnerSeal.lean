module
public import DCH.Unified.Merger.SpineFront.OwnerCollect
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

namespace Crossing
open ArchivePath CutList

def Sealed (h : Heap) (z : SiteData) :=
  ∃ row, h.lookup z.addr = some row ∧ row 9 = .nil ∧
    ∀ i : Fin 10, 2 ≤ i.val → i.val ≤ 5 → row i = siteRow z .nil .nil .nil .nil .nil i

structure Box (x : Data) (z : SiteData) (o : OwnerRec) (h : Heap) : Prop where
  own : z.owner = some o
  empty : z.inner = []
  sealedRow : Sealed h z
  body : ∃ g, ClosedSite x g z ∧ ∀ i ∈ contentKeys z, h.lookup i = g.lookup i
  control : ∃ q, h.lookup o.addr = some q ∧ q 9 = .nil ∧
    ∀ i : Fin 10, i.val < 6 → q i = ownerRow o z.addr false i

variable {h g k base : Heap} {root i : ℕ} {x : Data} {z : SiteData} {o : OwnerRec}
  {a b : Lists}

theorem Sealed.update (sealedRow : Sealed h z) (p : Option ℕ) (j : Fin 10) (w : Word)
    (off : j.val < 2 ∨ j.val = 7 ∨ j.val = 8) : Sealed (updField h p j w) z := by
  obtain ⟨q,lk,nil,fields⟩ := sealedRow
  obtain ⟨_,rd,eq⟩ := read_update lk p j w
  refine ⟨_,rd,?_,fun i lo hi => ?_⟩
  · rw [eq,ite_eq_right (by omega),nil]
  rw [eq,ite_eq_right (by omega),fields i lo hi]

theorem Sealed.trim (sealedRow : Sealed h z) (tr : Trail h a g b) : Sealed g z := by
  induction tr with
  | start => exact sealedRow
  | cut _ _ _ ih => exact (ih.update _ _ _ (by decide)).update _ _ _ (by decide)

theorem Box.build (box : Box x z o h) (nd : z.ids.Nodup) : Ready z h := by
  obtain ⟨own,empty,⟨_,rd,nil,fields⟩,⟨_,cl,body⟩,_,lk,stop,_⟩ := box
  exact ready own cl empty nd body rd nil fields lk stop

theorem Box.move (box : Box x z o h) (sealedRow : Sealed g z)
    (same : ∀ i ∈ o.addr :: contentKeys z, g.lookup i = h.lookup i) : Box x z o g := by
  obtain ⟨own,empty,_,⟨_,cl,body⟩,_,lk,last,ptr⟩ := box
  exact ⟨own,empty,sealedRow,⟨_,cl,fun i m => (same _ (.tail _ m)).trans (body i m)⟩,
    _,(same _ List.mem_cons_self).trans lk,last,ptr⟩

theorem ninth {old : Row} (graph : Graph x root base) (ov : SpineOverlay x g h)
    (m : i ∈ x.both.flatMap SiteData.ids) (rd : g.lookup i = some old) :
    ∃ q, h.lookup i = some q ∧ q 9 = old 9 ∧ ∀ j : Fin 10, j.val < 6 → q j = old j := by
  obtain ⟨q,lk,fields⟩ := ov.rows _ _ rd
  refine ⟨q,lk,?_,fun j lt => (fields j).resolve_right fun e => lt.not_ge e.1⟩
  rcases fields 9 with same|⟨_,_,_,p,n,addr,port⟩
  · exact same
  have no (d : Bool) (phase : SpineCore.Phase) (hit : p ∈ (jobs x d phase).map phase.patch) :
      False := by
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp hit
    cases phase with
    | lane => simp +decide [Phase.patch] at port
    | site =>
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp me
      cases e : z.owner <;> simp +decide [Phase.patch,siteEntry,e] at port
    | cut =>
      obtain ⟨c,mc,rfl⟩ := List.mem_map.mp me
      exact (List.nodup_append.mp (List.nodup_cons.mp graph.unique).2).2.2 _
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,Cut.both mc,List.mem_cons_self⟩)) _ m addr
  simp only [schedule,List.mem_append,List.not_mem_nil,or_false] at n
  rcases n with n|n|n|n|n|n <;> exact (no _ _ n).elim

end Crossing

end DCH.Unified.Merger.SpineFront
