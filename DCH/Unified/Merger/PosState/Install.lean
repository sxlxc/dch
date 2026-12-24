module

public import DCH.Unified.Merger.PosState.Book
public import DCH.Unified.Merger.PosState.Chains
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine DirectLinks
open FingerTree24Mut (Step)
open scoped Classical

namespace Shelves
open SiteWorklistFast (FastSite)
open Trees
variable {s : State} {h : Rows 10} {z : Shelf} {x : FastSite} {b : Bool}

theorem fill_runs (b : Bool) (a : Fingers s x) (heap : s.heap = openRows h x z)
    (fresh : Fresh h z) (p : s.reg 20 = .ptr z.site) (q : s.reg 21 = .ptr z.book)
    (l : s.reg 22 = .ptr z.left) (r : s.reg 23 = .ptr z.right) :
    ∃ t, ((fill b).toRoutine 8).Runs s t 15 s.size ∧ t.heap = add h b x z ∧
      t.reg 20 = .ptr z.site ∧ Trees.Saved s t := by
  have rd : s.heap.lookup z.site = some blank := by
    rw [heap,openRows,Finmap.lookup_insert_of_ne _ fresh.site.1,
      Finmap.lookup_insert_of_ne _ fresh.site.2.1,Finmap.lookup_insert]
  let t : State := ⟨(s.put 24 (.scalar (if b then 1 else 0))).reg,add h b x z⟩
  have book : s.heap.lookup z.book = some x.cell.row := by
    rw [heap,openRows,Finmap.lookup_insert_of_ne _ fresh.right.2.1.symm,
      Finmap.lookup_insert_of_ne _ fresh.left.1.symm,Finmap.lookup_insert_of_ne _ fresh.site.2.2.1.symm,
      Finmap.lookup_insert]
  have eq : (s.heap.insert z.site (siteRow b x z)).insert z.book (bound x z).cell.row =
      add h b x z := by
    rw [heap,openRows,Shrink.switch fresh.site.2.1,Shrink.switch fresh.site.1,Shrink.overwrite,
      Shrink.switch fresh.site.2.2.1,Shrink.switch fresh.right.2.1,Shrink.switch fresh.left.1,
      Shrink.overwrite]
    rfl
  have ev : (fill b).exec s = some t := by
    rw [show t = ⟨t.reg,(s.heap.insert z.site (siteRow b x z)).insert z.book
      (bound x z).cell.row⟩ by rw [eq]]
    have ne := fresh.site.2.2.1.symm
    simp +decide [fill,Step.exec,Step.seqList,Store.put,t,p,q,l,r,rd,a.root,
      siteRow,directoryRow,ne,book,bound_row]
    rfl
  exact ⟨t,(Step.sound _ _ ev).1,rfl,by simp +decide [t,Store.put,p,Trees.Saved]⟩

def install (b : Bool) : Code := .seq 8 (discover b) (.seq 8 ((book b).toRoutine 8)
  (.seq 8 (pair.toRoutine 8) ((fill b).toRoutine 8)))

theorem install_runs {dir n : ℕ} (pin : Pin h dir b n x) (inc : Seed.Contains h s.heap)
    (top : s.reg 9 = .ptr dir) :
    ∃ t z, (install b).Runs s t (15*n+64) (s.size+4) ∧
      t.heap = add s.heap b x z ∧ Fresh s.heap z ∧ t.reg 20 = .ptr z.site ∧ Trees.Saved s t := by
  obtain ⟨u,one,hu,su,f⟩ := discover_runs pin inc top
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := pin
  obtain ⟨v,i,two,hv,free,ptr,fv,sv⟩ := book_runs f
  obtain ⟨w,z,three,hw,nz,site,book,left,right,fw,sw⟩ := pair_runs fv hv free ptr
  obtain ⟨t,four,ht,head,st⟩ := fill_runs b fw hw nz site book left right
  have uv := one.output_size
  have vv := two.output_size
  have wv := three.output_size
  rw [hu] at ht nz
  refine ⟨t,z,(Routine.seq_runs 8 one (Routine.seq_runs 8 two (Routine.seq_runs 8 three four))).mono
    (by omega) (by omega),ht,nz,head,?_⟩
  unfold Trees.Saved at *;grind

end Shelves

end DCH.Unified.Merger.PosState
