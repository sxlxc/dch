module

public import DCH.Unified.Merger.SmallSideMerger.Publish
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SmallSideMerger
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine
open FingerTree24Mut (Step)
open scoped Classical


def indexSmall : CertRefine.Program := .seq 8 orient (.seq 8 wire (.seq 8 Scrub.code publishSmall))

theorem indexSmall_runs {s : Mem} {a frame : Rows 10} {d : Directory} {I : Inputs}
    {A B : List Cell} (legal : I.Legal) (small : SmallSide I)
    (load : Loaded d I A B a) (heap : s.heap = a ∪ frame) (dis : a.Disjoint frame)
    (dir : DirStored10 d frame I.points) (cur : s.reg 0 = head A) (other : s.reg 1 = head B)
    (acc : s.reg 2 = .nil) (nil : s.reg 3 = .nil) (la : s.reg 11 = head A)
    (lb : s.reg 10 = head B) :
    ∃ t i owned vs, indexSmall.Runs s t (150*(1+I.left.length+I.right.length)) (s.size+1) ∧
      Published d I vs frame t i owned ∧ vs ⊆ A ++ B ∧ t.reg 11 = lastPtr vs ∧
        ∀ us, us ⊆ A ++ B → us.map Cell.point = I.visible → SmallRep d i I (table us) owned := by
  obtain ⟨u,side,xs,ys,out,b,one,hu,db,o,g,p,sub,inc,sp⟩ :=
    orient_runs legal small load heap dis dir cur other acc nil la lb
  obtain ⟨v,h,two,hv,dh,gh,x,y,pv,last,top,spare⟩ := wire_runs hu db g p sp
  obtain ⟨w,j,clean,hw,dj,gj,pw,lw,tw⟩ := Scrub.runs hv dh gh x y pv last spare
  obtain ⟨t,i,owned,three,result,endp,adopt⟩ := publishSmall_runs legal dir hw dj o gj gj.prev gj.prevHull pw lw
  have su := one.output_size
  have sv := two.output_size
  have sw := clean.output_size
  have total : xs.length + ys.length = I.left.length + I.right.length := by
    have e := congrArg List.length o.1
    have f := congrArg List.length o.2.1
    cases side <;> simp [Inputs.side] at e f <;> omega
  have len : xs.length ≤ I.left.length+I.right.length := by
    have e := congrArg List.length o.1
    cases side <;> simp [Inputs.side] at e <;> omega
  have size : out.length ≤ I.left.length+I.right.length := by
    have e := congrArg List.length g.order
    rw [List.length_map] at e
    exact e.le.trans (visible_bound I)
  exact ⟨t,i,owned,out,(Routine.seq_runs 8 one (Routine.seq_runs 8 two (Routine.seq_runs 8 clean three))).mono
    (by omega) (by omega),result,sub,endp.trans (tw.trans top),
    fun us sub => adopt us (List.Subset.trans sub inc)⟩

def createSmallRoutine : CertRefine.Program :=
  .seq 8 loadRoutine (.seq 8 indexSmall (buildReportPacketRoutine 5))

theorem createSmallRoutine_runs (d : Directory) (I : Inputs) (s : Mem)
    (frame : Rows 10) (aa bb : List ℕ) (legal : I.Legal) (small : SmallSide I)
    (heap : s.heap = frame) (dir : DirStored10 d frame I.points)
    (left : Packet10 d frame (s.reg 0) I.left aa)
    (right : Packet10 d frame (s.reg 1) I.right bb)
    (_na : aa.Nodup) (_nb : bb.Nodup) :
    ∃ t owned rows root loc work ads,
      createSmallRoutine.Runs s t work
        (C_sm * (1 + I.left.length + I.right.length) + frame.keys.card) ∧
      t.heap = owned ∪ rows ∪ frame ∧ owned.Disjoint frame ∧ rows.Disjoint frame ∧
      owned.Disjoint rows ∧ rows.keys = ads.toFinset ∧ ads.Nodup ∧ t.reg 9 = .ptr root ∧
      SmallRep d root I loc owned ∧ ReportPacket10 d t.heap loc (t.reg 0) I.visible ads ∧
      work + 0 ≤ C_sm * (1 + I.left.length + I.right.length) := by
  subst frame
  obtain ⟨u,a,A,B,load,ua,da,h,cur,other,acc,nil,la,lb⟩ := loadRoutine_runs s dir left right
  obtain ⟨v,i,owned,vs,run,z,_⟩ :=
    indexSmall_runs legal small h ua da dir cur other acc nil la lb
  obtain ⟨t,rows,ads,emit,ht,dr,df,keys,nd,_,pkt,pres⟩ :=
    buildReportPacketRoutine_runs v owned s.heap 5 z.heap z.cur z.src z.based (table_named z.order)
  rw [z.order] at pkt
  have len : vs.length = I.visible.length := by simpa using congrArg List.length z.order
  have bound := visible_bound I
  have su := load.output_size
  have sv := run.output_size
  have sz : s.heap.keys.card = s.size := rfl
  refine ⟨t,owned,rows,i,table vs,_,ads,(Routine.seq_runs 8 load (Routine.seq_runs 8 run emit)).mono
    le_rfl ?_,ht,z.dis,df,dr,keys,nd,(pres 9 (by decide)).trans z.root,z.rep,pkt,?_⟩
  all_goals unfold C_sm;omega

end DCH.Unified.Merger.SmallSideMerger
