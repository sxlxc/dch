module

public import DCH.Unified.Merger.PosState.Sites
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine DirectLinks
open FingerTree24Mut (Step)
open scoped Classical

open Shelves GuardWindow
open SiteWorklistFast (FastSite FastWorklistRep)
variable {d : Directory} {dir i phi : ℕ} {I : Inputs} {loc : LocatorTable}
  {owned h : Rows 10} {x y : FastSite} {l r : Shelf}

theorem Assembly.records (a : Assembly d dir I loc phi owned i h x y l r) (f : Rows 10) :
    (owned ∪ f).lookup dir = some (outer i l r) ∧
    Records (owned ∪ f) false x l ∧ Records (owned ∪ f) true y r := by
  have both : Seed.Contains (deck h x y l r) (owned ∪ f) := by
    intro j v e
    have m := Finmap.mem_of_lookup_eq_some e
    have ne : j ≠ dir := fun eq => a.fresh (eq ▸ m)
    rw [a.eq,Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr m)),
      Finmap.lookup_insert_of_ne _ ne,e]
  exact ⟨by rw [a.eq,Finmap.lookup_union_left (by simp),Finmap.lookup_insert],
    a.low.records.move (fun _ _ e => both _ _ (a.high.sub _ _ e)),a.high.records.move both⟩

theorem Trees.Pin.incident {b : Bool} {n : ℕ} {g : Rows 10} (a : Trees.Pin h i b n x)
    (u : Records g b x l) :
    Incident g false (.ptr l.left) (.ptr l.site) ∧
    Incident g true (.ptr l.right) (.ptr l.site) := by
  obtain ⟨_,_,_,w,is,q,t,_,_,_,_,_,ne,_,_,_,rfl⟩ := a
  refine ⟨.inward u.left ?_ rfl,.inward u.right ?_ rfl⟩
  · change Splitter.firstPtr is ≠ .nil
    cases is <;> simp [Splitter.firstPtr,FingerTree24Mut.optPtr] at *
  change Splitter.lastPtr is ≠ .nil
  simp [Splitter.lastPtr,List.getLast?_eq_getLast_of_ne_nil ne,FingerTree24Mut.optPtr]

theorem PosRep.toFastWorklist (z : PosRep d dir I loc phi owned) (f : Rows 10) :
    ∃ i h x y l r a b k, Assembly d dir I loc phi owned i h x y l r ∧
      (owned ∪ f).lookup dir = some (outer i l r) ∧
      FastWorklistRep a (.ptr l.book) [bound x l] (owned ∪ f) ∧
      FastWorklistRep b (.ptr r.book) [bound y r] (owned ∪ f) ∧
      SiteWorklistFast.Active.Descriptors a (bound x l)
        (mark x.cell.first l.site) (mark x.cell.last l.site) ∧
      SiteWorklistFast.Active.Descriptors b (bound y r)
        (mark y.cell.first r.site) (mark y.cell.last r.site) ∧
      phi = posPhi (potential I (selectedOrigins I) k) x y + C_conv * volume I := by
  obtain ⟨i,h,x,y,l,r,u⟩ := z.parts
  obtain ⟨hdr,p,q⟩ := u.records f
  have sub : Seed.Contains h (owned ∪ f) := by
    intro j v e
    have rd := u.sub _ _ e
    rw [Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd),rd]
  obtain ⟨a,al,dl⟩ := p.fast u.left sub u.low
  have free (j) (a : j ∉ add h false x l) : j ∉ h := by
    intro m
    obtain ⟨v,e⟩ := Finmap.mem_iff.mp m
    exact a (Finmap.mem_of_lookup_eq_some (u.low.sub _ _ e))
  have high : Fresh h r :=
    ⟨free _ u.high.book,⟨u.high.left.1,free _ u.high.left.2⟩,
      ⟨u.high.right.1,u.high.right.2.1,free _ u.high.right.2.2⟩,
      u.high.site.1,u.high.site.2.1,u.high.site.2.2.1,free _ u.high.site.2.2.2⟩
  obtain ⟨b,ar,dr⟩ := q.fast u.right sub high
  obtain ⟨k,eq⟩ := u.balance
  exact ⟨i,h,x,y,l,r,a,b,k,u,hdr,al,ar,dl,dr,eq⟩

theorem PosRep.site_indices (z : PosRep d dir I loc phi owned) (f : Rows 10) :
    ∃ i h x y l r, Assembly d dir I loc phi owned i h x y l r ∧
      (∀ p ∈ I.left, SiteIndexRep (owned ∪ f) [entry l x false p] (incidences l)) ∧
      (∀ p ∈ I.right, SiteIndexRep (owned ∪ f) [entry r y true p] (incidences r)) := by
  obtain ⟨i,h,x,y,l,r,u⟩ := z.parts
  obtain ⟨_,p,q⟩ := u.records f
  exact ⟨i,h,x,y,l,r,u,fun v _ => p.index v,fun v _ => q.index v⟩

end DCH.Unified.Merger.PosState
