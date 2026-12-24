module

public import DCH.Unified.Merger.PhysMergerWindow.Visible
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical

namespace Hull
open DirectLinks (DLL)
open Arena (back front)

def publish : CertRefine.Program :=
  .seq 8 (rCopy 0 11) (.seq 8 (buildReportPacketRoutine 9) (.seq 8 (rClear 8) splice))

variable {s : Mem} {d : Directory} {I J : Inputs} {loc : LocatorTable} {h frame : Rows 10}
    {pre post : List Point} {cs : List Cell}

/-- Publish the newly exposed arc and join it in place. The input arc
uses successor links only. The loop installs all missing predecessors and
repairs both external links, including deletion with no report cells. -/
theorem publish_runs (a : Exposed d I J loc pre post cs h)
    (inj : Set.InjOn d.base (↑J.points : Set Point))
    (heap : s.heap = h ∪ frame) (dis : h.Disjoint frame)
    (prev : s.reg 10 = back (pre.map loc.locate) .nil)
    (cur : s.reg 0 = head cs) (after : s.reg 12 = front (post.map loc.locate) .nil) :
    let next := Update.nextTable I J loc cs
    let ps := I.report J
    ∃ t g out ads, publish.Runs s t (49*ps.length+26) (s.size+2*ps.length) ∧
      t.heap = g ∪ out ∪ frame ∧ g.Disjoint frame ∧ out.Disjoint frame ∧
      g.Disjoint out ∧ out.keys = ads.toFinset ∧ ads.Nodup ∧ ads.length = ps.length ∧
      t.reg 9 = s.reg 9 ∧ ReportPacket10 d t.heap next (t.reg 0) ps ads ∧
      next.Valid J ∧ (∀ q ∈ I.visible, q ∈ J.visible → next.locate q = loc.locate q) ∧
      Update.Shells d g next J ∧ DLL g 8 9 .nil (J.visible.map next.locate) ∧
      Edit h g (J.visible.map next.locate) := by
  intro next ps
  obtain ⟨valid,shells,eq,nd,live⟩ := a.layout inj
  let w := s.put 11 (s.reg 0)
  have save : (rCopy 0 11).Runs s w 1 s.size := rCopy_runs ..
  have src : Copy.Source w.heap (.report 9) cs := by
    apply reportSource_mono a.arc
    intro c m
    obtain ⟨_,lk,_⟩ := Update.read_report a.arc c m
    change s.heap.lookup _ = _
    rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk)]
  obtain ⟨u,out,ads,go,hu,ho,ofr,keys,nodup,len,pkt,keep⟩ :=
    buildReportPacketRoutine_runs w h frame 9 heap (by simp +decide [w,Store.put,cur])
      src a.bases (Update.names loc a.points)
  let v := u.put 8 .nil
  have clear : (rClear 8).Runs u v 1 u.size := rClear_runs ..
  obtain ⟨_,left⟩ := a.left
  obtain ⟨_,right⟩ := a.right
  rw [rows_union_assoc] at hu
  have ports (i : Fin 16) (hi : 9 ≤ i.val) : v.reg i = w.reg i := by
    have ne : i ≠ 8 := by omega
    simp [v,Store.put,ne,keep _ hi]
  obtain ⟨t,g,join,packet,root,ht,dg,edit,dll⟩ := splice_runs (s:=v) hu
    (rows_disjoint_union_right.mpr ⟨ho,dis⟩) (by simp [v,Store.put])
    (by rw [ports 10 (by decide)];simp +decide [w,Store.put,prev])
    (by rw [ports 11 (by decide)];simp [w,Store.put,cur])
    (by rw [ports 12 (by decide)];simp +decide [w,Store.put,after])
    left a.arc right nd live
  have size := go.output_size
  have vs : v.size = u.size := rfl
  have ws : w.size = s.size := rfl
  have length : cs.length = ps.length := by simpa using congrArg List.length a.points
  obtain ⟨gout,gfr⟩ := rows_disjoint_union_right.mp dg
  have top : t.reg 9 = s.reg 9 := by
    rw [root,ports 9 (by decide)];simp +decide [w,Store.put]
  refine ⟨t,g,out,ads,(Routine.seq_runs 8 save (Routine.seq_runs 8 go
    (Routine.seq_runs 8 clear join))).mono (by omega) (by omega),
    ht.trans (rows_union_assoc ..).symm,gfr,ofr,gout,keys,nodup,len.trans length,
    top,?_,valid,Update.stable I J loc cs,edit.shells shells,eq.symm ▸ dll,eq.symm ▸ edit⟩
  rw [packet,show v.reg 0 = u.reg 0 by simp +decide [v,Store.put]]
  rw [a.points] at pkt
  apply Report.movePacket pkt
  intro i m
  have hit : i ∈ out ∪ frame := Finmap.mem_union.mpr
    (.inl (Finmap.mem_keys.mp (keys.symm ▸ List.mem_toFinset.mpr m)))
  rw [ht,hu,Finmap.lookup_union_right (fun z => dg _ z hit),
    Finmap.lookup_union_right (fun z => rows_disjoint_union_right.mpr ⟨ho,dis⟩ _ z hit)]

end Hull

end DCH.Unified.Merger.PhysMergerWindow
