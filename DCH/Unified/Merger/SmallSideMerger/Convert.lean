module

public import DCH.Unified.Merger.SmallSideMerger.Collect
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SmallSideMerger
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine
open FingerTree24Mut (Step)
open scoped Classical


def enter : Step 16 10 := .seqList [.copy 0 11,.copy 1 10,.clear 2,.clear 3]

def convertToSmallRoutine : CertRefine.Program :=
  .seq 8 (enter.toRoutine 8) (.seq 8 indexSmall collectReport)

/-- Conversion takes ownership of two unindexed source lists, including
their caches. No original locator is copied or discarded. -/
theorem convert_runs (d : Directory) (I J : Inputs) (old : LocatorTable)
    (s : Mem) (a frame : Rows 10) (A B : List Cell) (legal : J.Legal) (small : SmallSide J)
    (load : Loaded d J A B a) (heap : s.heap = a ∪ frame) (dis : a.Disjoint frame)
    (dir : DirStored10 d frame J.points) (cur : s.reg 0 = head A) (other : s.reg 1 = head B)
    (mask : VisibleSet d frame I J) (surv : Surviving I J old (A ++ B)) :
    ∃ t owned out i loc work ads, convertToSmallRoutine.Runs s t work
        (C_sm * (1 + J.left.length + J.right.length) + frame.keys.card) ∧
      t.heap = owned ∪ out ∪ frame ∧ owned.Disjoint frame ∧ out.Disjoint frame ∧
      owned.Disjoint out ∧ out.keys = ads.toFinset ∧ ads.Nodup ∧ t.reg 9 = .ptr i ∧
      SmallRep d i J loc owned ∧
      (∀ q ∈ I.visible, q ∈ J.visible → loc.locate q = old.locate q) ∧
      ReportPacket10 d t.heap loc (t.reg 0) (I.report J) ads ∧
      work ≤ C_sm * (1 + J.left.length + J.right.length) := by
  let u := (((s.put 11 (head A)).put 10 (head B)).put 2 .nil).put 3 .nil
  have start : (enter.toRoutine 8).Runs s u 7 s.size :=
    (Step.sound _ _ (by simp +decide [enter,Step.exec,Step.seqList,u,Store.put,cur,other])).1
  obtain ⟨v,i,owned,vs,build,z,sub,last,adopt⟩ :=
    indexSmall_runs (s:=u) legal small load heap dis dir
      (by simp +decide [u,Store.put,cur]) (by simp +decide [u,Store.put,other])
      (by simp +decide [u,Store.put]) (by simp [u,Store.put])
      (by simp +decide [u,Store.put]) (by simp +decide [u,Store.put])
  obtain ⟨inc,order,stable,names⟩ := reuse_spec surv sub load.info.2.2.2.2.1 z.order
  obtain ⟨t,out,ads,emit,ht,df,sep,keys,nd,ptr,pkt⟩ := collectReport_runs z mask last names
  have sz : s.size = 2*(J.left.length+J.right.length)+frame.keys.card := by
    rw [Store.size,heap,rows_union_card dis,load.info.2.2.1]
  have su : u.size = s.size := rfl
  have sv := build.output_size
  have len : vs.length = J.visible.length := by simpa using congrArg List.length z.order
  have bound := visible_bound J
  refine ⟨t,owned,out,i,_,_,ads,(Routine.seq_runs 8 start (Routine.seq_runs 8 build emit)).mono
    le_rfl ?_,ht,z.dis,df,sep,keys,nd,ptr,adopt _ inc order,stable,pkt,?_⟩
  all_goals unfold C_sm;omega

theorem convertToSmallRoutine_runs (d : Directory) (I : Inputs) (old : LocatorTable)
    (side : Bool) (p : Point) (L : List Point) (s : Mem) (a frame : Rows 10) (A B : List Cell)
    (edit : LegalReplace I side p L) (small : SmallSide (I.replace side p L))
    (load : Loaded d (I.replace side p L) A B a) (heap : s.heap = a ∪ frame) (dis : a.Disjoint frame)
    (dir : DirStored10 d frame (I.replace side p L).points)
    (cur : s.reg 0 = head A) (other : s.reg 1 = head B)
    (mask : VisibleSet d frame I (I.replace side p L))
    (surv : Surviving I (I.replace side p L) old (A ++ B)) :
    let J := I.replace side p L
    ∃ t owned out i loc work ads, convertToSmallRoutine.Runs s t work
        (C_sm * (1 + I.left.length + I.right.length + L.length) + frame.keys.card) ∧
      t.heap = owned ∪ out ∪ frame ∧ owned.Disjoint frame ∧ out.Disjoint frame ∧
      owned.Disjoint out ∧ out.keys = ads.toFinset ∧ ads.Nodup ∧ t.reg 9 = .ptr i ∧
      SmallRep d i J loc owned ∧
      (∀ q ∈ I.visible, q ∈ J.visible → loc.locate q = old.locate q) ∧
      ReportPacket10 d t.heap loc (t.reg 0) (I.report J) ads ∧
      work ≤ C_sm * (1 + I.left.length + I.right.length + L.length) := by
  obtain ⟨t,h,r,i,l,k,ads,run,ht,df,dr,sep,keys,nd,ptr,rep,stable,pkt,fee⟩ :=
    convert_runs d I _ old s a frame A B edit.result small load heap dis dir cur other mask surv
  have size := size_after edit
  dsimp only at size ⊢
  refine ⟨t,h,r,i,l,k,ads,run.mono le_rfl ?_,ht,df,dr,sep,keys,nd,ptr,rep,stable,pkt,fee.trans ?_⟩
  all_goals unfold C_sm;omega

end DCH.Unified.Merger.SmallSideMerger
