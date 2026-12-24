module

public import DCH.Unified.Merger.PosState.Relocate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine DirectLinks
open FingerTree24Mut (Step)
open scoped Classical

namespace Relocate
open SmallSideMerger

theorem publish_runs {s : Mem} {d : Directory} {old dir : ℕ} {loc : LocatorTable}
    {J : Inputs} {report : List Point} {ads : List ℕ} {owned out frame : Rows 10} {v : Row}
    (rep : SmallRep d old J loc owned)
    (heap : s.heap = owned ∪ out ∪ frame.insert dir v)
    (df : owned.Disjoint (frame.insert dir v)) (ofr : out.Disjoint (frame.insert dir v))
    (sep : owned.Disjoint out) (keys : out.keys = ads.toFinset)
    (src : s.reg 9 = .ptr old) (dst : s.reg 15 = .ptr dir)
    (fresh : dir ∉ frame) (away : ∀ p ∈ J.points, d.base p ≠ dir)
    (pkt : ReportPacket10 d s.heap loc (s.reg 0) report ads) :
    ∃ t g, move.Runs s t 44 s.size ∧ t.heap = g ∪ out ∪ frame ∧
      g.Disjoint frame ∧ out.Disjoint frame ∧ g.Disjoint out ∧
      t.reg 9 = .ptr dir ∧ SmallRep d dir J loc g ∧
      ReportPacket10 d t.heap loc (t.reg 0) report ads := by
  obtain ⟨b,xs,ys,vs,h,o,graph,x,y,free,eq,names⟩ := rep.data
  let r := SmallSideMerger.header b xs ys vs
  have mem : old ∈ owned := by rw [eq];simp
  have sub (i) (m : i ∈ h) : i ∈ owned := by rw [eq];exact Finmap.mem_insert.mpr (.inr m)
  have n : dir ∉ owned := fun m => df _ m (Finmap.mem_insert.mpr (.inl rfl))
  have nh : dir ∉ h := fun m => n (sub _ m)
  have no : dir ∉ out := fun m => ofr _ m (Finmap.mem_insert.mpr (.inl rfl))
  have ne : dir ≠ old := fun e => n (e.symm ▸ mem)
  have fo : old ∉ frame.insert dir v := df _ mem
  have oo : old ∉ out := sep _ mem
  have dfs : owned.Disjoint frame := fun i m k => df i m (Finmap.mem_insert.mpr (.inr k))
  have ofs : out.Disjoint frame := fun i m k => ofr i m (Finmap.mem_insert.mpr (.inr k))
  have prep : s.heap = (((h ∪ out) ∪ frame).insert dir v).insert old r := by
    rw [heap,eq,← rows_insert_union oo,← rows_insert_union fo,
      split_header (show dir ∉ h ∪ out by simp [nh,no])]
  obtain ⟨t,run,ht,ptr,keep⟩ := move_runs prep
    (by simp [free,oo,show old ∉ frame from dfs _ mem]) ne src dst
  rw [rows_insert_union fresh,rows_insert_union no] at ht
  have go : (h.insert dir r).Disjoint out :=
    rows_disjoint_insert_left (fun i m => sep _ (sub i m)) no
  refine ⟨t,_,run,ht,rows_disjoint_insert_left (fun i m => dfs _ (sub i m)) fresh,
    ofs,go,ptr,⟨rep.legal,⟨b,xs,ys,vs,h,o,graph,x,y,nh,rfl,names⟩,?_,rep.bases.2⟩,?_⟩
  · intro p m hit
    rw [keys_insert_eq,Finset.mem_insert] at hit
    exact hit.elim (away p m) (fun k => rep.bases.1 p m
      (Finmap.mem_keys.mpr (sub _ (Finmap.mem_keys.mp k))))
  rw [keep]
  apply move_packet pkt
  intro i m
  have live : i ∈ out := Finmap.mem_keys.mp (keys.symm ▸ List.mem_toFinset.mpr m)
  rw [heap,ht,rows_union_assoc,rows_union_assoc,
    Finmap.lookup_union_right (fun k => go i k live),
    Finmap.lookup_union_right (fun k => sep i k live),
    Finmap.lookup_union_left live,Finmap.lookup_union_left live]

end Relocate

end DCH.Unified.Merger.PosState
