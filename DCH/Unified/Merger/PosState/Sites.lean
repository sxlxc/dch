module

public import DCH.Unified.Merger.PosState.Outer
public import DCH.Unified.Merger.GuardWindow.Sites
public import DCH.Unified.Merger.SiteWorklistFast.Dispatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine DirectLinks
open FingerTree24Mut (Step)
open scoped Classical

open SiteWorklistFast (FastSite FastWorklistRep)
open GuardWindow
namespace Shelves
variable {h g : Rows 10} {b : Bool} {x : FastSite} {z : Shelf}

def entry (z : Shelf) (x : FastSite) (b : Bool) (p : Point) : GuardWindow.Header :=
  ⟨z.site,z.left,z.right,b,x.cell.splitterHandle,.ptr z.book,p⟩

def incidences (z : Shelf) := [(z.left,false,z.site),(z.right,true,z.site)]

structure Records (h : Rows 10) (b : Bool) (x : FastSite) (z : Shelf) : Prop where
  book : h.lookup z.book = some (bound x z).cell.row
  site : h.lookup z.site = some (siteRow b x z)
  left : h.lookup z.left = some (mark x.cell.first z.site)
  right : h.lookup z.right = some (mark x.cell.last z.site)

theorem Fresh.records (a : Fresh h z) : Records (add h b x z) b x z := by
  obtain ⟨_,⟨lb,_⟩,⟨rl,rb,_⟩,sr,sl,sb,_⟩ := a
  constructor <;> simp [add,lb.symm,rl.symm,rb.symm,sr.symm,sl.symm,sb.symm]

theorem Records.move (r : Records h b x z) (inc : Seed.Contains h g) : Records g b x z :=
  ⟨inc _ _ r.book,inc _ _ r.site,inc _ _ r.left,inc _ _ r.right⟩

theorem Records.index (r : Records h b x z) (p : Point) :
    SiteIndexRep h [entry z x b p] (incidences z) := by
  refine ⟨⟨?_,?_,?_⟩,by simp,?_⟩
  · intro a m
    obtain rfl := List.mem_singleton.mp m
    exact Finmap.mem_of_lookup_eq_some r.site
  · intro a m
    obtain rfl := List.mem_singleton.mp m
    simp +decide [entry,at_read r.site,siteRow,directoryRow] ; rfl
  · intro a m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨Finmap.mem_of_lookup_eq_some r.left,List.mem_cons_self,at_read r.left 2⟩
    obtain rfl := List.mem_singleton.mp m
    exact ⟨Finmap.mem_of_lookup_eq_some r.right,List.mem_cons_self,at_read r.right 3⟩
  exact ⟨at_read r.site 8,at_read r.site 9,trivial⟩

theorem Records.fast {i n : ℕ} (r : Records g b x z) (pin : Trees.Pin h i b n x)
    (inc : Seed.Contains h g) (fresh : Fresh h z) :
    ∃ frame, FastWorklistRep frame (.ptr z.book) [bound x z] g ∧
      SiteWorklistFast.Active.Descriptors frame (bound x z)
        (mark x.cell.first z.site) (mark x.cell.last z.site) := by
  obtain ⟨_,_,_,w,is,q,t,_,_,_,_,_,_,sub,own,_,rfl⟩ := pin
  have contain : Seed.Contains t (g.erase z.book) := by
    intro j v l
    have rd := sub _ _ l
    have ne : j ≠ z.book := fun e => fresh.book (e ▸ Finmap.mem_of_lookup_eq_some rd)
    rw [Finmap.lookup_erase_ne ne];exact inc _ _ rd
  obtain ⟨frame,eq,dis⟩ := DirectLinks.separate contain
  have no : z.book ∉ t ∪ frame := by rw [← eq];simp
  have back : (g.erase z.book).insert z.book (bound (openSite b w is q) z).cell.row = g := by
    apply Finmap.ext_lookup
    intro j
    by_cases e : j = z.book
    · subst j;rw [Finmap.lookup_insert,r.book]
    rw [Finmap.lookup_insert_of_ne _ e,Finmap.lookup_erase_ne e]
  have read {j v} (lk : g.lookup j = some v) (ne : j ≠ z.book) (no : j ∉ h) :
      frame.lookup j = some v := by
    have away : j ∉ t := by
      intro m
      obtain ⟨_,k⟩ := Finmap.mem_iff.mp m
      exact no (Finmap.mem_of_lookup_eq_some (sub _ _ k))
    have l : (g.erase z.book).lookup j = some v := (Finmap.lookup_erase_ne ne).trans lk
    rw [eq,Finmap.lookup_union_right away] at l
    exact l
  refine ⟨frame,?_,⟨_,rfl,read r.left fresh.left.1 fresh.left.2⟩,
    ⟨_,rfl,read r.right fresh.right.2.1 fresh.right.2.2⟩⟩
  rw [← back,eq]
  exact .cons own .nil dis no

end Shelves

end DCH.Unified.Merger.PosState
