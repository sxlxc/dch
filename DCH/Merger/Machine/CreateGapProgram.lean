module

public import DCH.Merger.Machine.CreateGapImage
public import DCH.Merger.Machine.CreateGapRead
public import DCH.Merger.Machine.CreateGapSeek
public import DCH.Merger.Machine.CreateGapEntry

/-! Native creation for separated source domains. After building the
two source tables, the program uses the public chain to find and store
the unique mixed bridge. Empty sources use the same entry point. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.GapCreate
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation SharedHandle.Alignment BridgeCode Capture
open scoped Classical

def writeGap : Routine R F := .seq 5 (face.code 5) (recordBridge.code 5)
def searchGap : Routine R F := .seq 5 seek writeGap
def initGap : Routine R F := .seq 5 (enter.code 5) (.branch (.equal 18 5) (.skip R F) searchGap)
def create : Routine R F := .seq 5 residentCreate initGap

def initTime (n : ℕ) := enter.cost+1+(sample.cost+2+n*(step.cost+2)+1+(face.cost+1+recordBridge.cost)+1)

theorem split_exclusive {I : Inputs} {g : Bool} (split : Separated (I.side g).toFinset (I.side (!g)).toFinset) : exclusive I := by
  apply Finset.disjoint_left.mpr;intro q l r
  cases g
  · exact lt_irrefl _ (split _ l _ r)
  · exact lt_irrefl _ (split _ r _ l)

theorem initialize_run (s : Mem) {h I A B loc room ids} (p : ResidentPacket s h I A B loc room ids)
    (gp : GeneralPosition I.points) {g : Bool} (split : Separated (I.side g).toFinset (I.side (!g)).toFinset) :
    ∃ (t : Mem) (k : Storage),initGap.Runs s t (initTime I.visible.length) s.size ∧
      Publish.Allocated k t.heap ids ∧ Nodes (interface create) t.heap (t.reg 2) ids (I.visible.map loc) ∧
      Image k I A B loc room ∧ k.keys=h.keys := by
  obtain ⟨dir,l,r,es,regs,rd,agree,_⟩ := p.table
  obtain ⟨u,en,hu,port,nil_,zero,flag,roots⟩ := enter_run s p rd agree
  have en_ := (enter.sound 5 en).1
  have us : u.size=s.size := congrArg (fun z : Storage => z.keys.card) hu
  by_cases empty : A=[] ∨ B=[]
  · have test : (Comparison.equal 18 5).target u=some true := by simp [Comparison.target,flag.mpr empty,nil_]
    have br := Routine.branch_runs (P:=Routine.skip R F) (Q:=searchGap) test (Routine.skip_runs u)
    have run := Routine.seq_runs 5 en_ br
    refine ⟨u,h,run.mono (by unfold initTime;omega) (by simp [us]),hu ▸ p.allocated,?_,blank_image p empty,rfl⟩
    rw [hu,port];exact nodes_port p.packet
  push Not at empty
  have nonempty (d : Bool) : (I.side d).toFinset.Nonempty := by
    rw [←rd.side_points d]
    have ne : cells d A B≠[] := by cases d;exact empty.1;exact empty.2
    exact ⟨_,List.mem_toFinset.mpr (List.mem_map_of_mem (f:=Cell.point) (List.head_mem ne))⟩
  let ex := split_exclusive split
  obtain ⟨e⟩ := ends_of_domains I (fun d => cells d A B) g rd.legal rd.side_points (nonempty _) (nonempty _) split
  obtain ⟨first,lh,rh⟩ := roots empty.1 empty.2
  have cp {i j w} (v : read h i j=some w) : read u.heap i j=some w := hu ▸ allocated_read p.allocated v
  have inc : Incoming u.heap I loc := by intro q m;obtain ⟨a,v,def_⟩ := p.image.bridges q m;exact ⟨a,cp v,def_⟩
  have links : Links u.heap 6 (I.visible.map loc) .nil := hu ▸ links_lift p.allocated p.image.neighbors.forward
  obtain ⟨v,seek_,hv,ey,ex_,keep⟩ := seek_run u I rd.legal gp ex loc (e.left.point,e.right.point) e.gap inc links first nil_ zero
  have heads (d : Bool) : v.reg (header d)=.ptr (headers l r d) := by
    cases d
    · exact (keep 16 (by decide)).trans lh
    · exact (keep 17 (by decide)).trans rh
  obtain ⟨w,faces,hw,xs,ys,as_,bs_,fport⟩ := face_run v e rd agree (fun _ _ _ m => hv ▸ cp m) ex_ ey ((keep 5 (by decide)).trans nil_) heads
  have pass_ {i j w'} (v : read h i j=some w') : read w.heap i j=some w' := hw ▸ hv ▸ cp v
  have lmem := List.mem_map_of_mem (f:=Cell.point) (Retained.side_in e.leftMem)
  have rmem := List.mem_map_of_mem (f:=Cell.point) (Retained.side_in e.rightMem)
  have left := p.rooms.slots _ lmem
  have right := p.rooms.slots _ rmem
  have xl := (left.room (loc:=loc) (room:=room) rfl rfl).resident true
  have yl := (right.room (loc:=loc) (room:=room) rfl rfl).resident false
  obtain ⟨t,paint,ht,_,_,_,_,hport⟩ := record_bridge_fields w e.last e.first e.left e.right _ _ (room e.left.point) (room e.right.point)
    xs ys as_ bs_ (pass_ (back_of_ready rd agree e.leftMem)) (pass_ (back_of_ready rd agree e.rightMem)) (pass_ left.first)
    (pass_ right.first) (pass_ right.second) (hw ▸ hv ▸ hu ▸ base_live p.allocated xl) (hw ▸ hv ▸ hu ▸ base_live p.allocated yl)
    (fun eq => Bool.noConfusion (p.rooms.unique _ lmem _ rmem true false eq).2)
  let out : Data := ⟨e.last,e.first,e.right⟩
  let incoming : Data := ⟨e.first,e.last,e.left⟩
  have mt := paint_mirror p.allocated out _ xl
  have mt' := paint_mirror mt.1 incoming (room e.right.point false) (by simpa only [Data.paint_keys] using yl)
  have newheap : t.heap=e.heap s.heap room := ht.trans (by rw [hw,hv,hu];rfl)
  have ptr : t.reg 2=s.reg 2 := hport.trans (fport.trans ((keep 2 (by decide)).trans port))
  have write_ := Routine.seq_runs 5 (face.sound 5 faces).1 (recordBridge.sound 5 paint).1
  have search_ := Routine.seq_runs 5 seek_ write_
  have go : u.reg 18≠.nil := fun eq => (flag.mp eq).elim empty.1 empty.2
  have test : (Comparison.equal 18 5).target u=some false := by simp [Comparison.target,nil_,go]
  have br := Routine.branch_runs (P:=Routine.skip R F) (Q:=searchGap) test search_
  have run := Routine.seq_runs 5 en_ br
  have vs : v.size=s.size := congrArg (fun z : Storage => z.keys.card) (hv.trans hu)
  have ws : w.size=s.size := congrArg (fun z : Storage => z.keys.card) (hw.trans (hv.trans hu))
  refine ⟨t,e.heap h room,run.mono (by rfl) (by simp [us,vs,ws]),?_,?_,painted_image p e gp ex,?_⟩
  · rw [newheap];exact mt'.1
  · rw [newheap,ptr];exact nodes_port (nodes_same residentCreate p.packet (fun i hi => (mt'.2 i hi).trans (mt.2 i hi)))
  · exact (incoming.paint_keys ..).trans (out.paint_keys ..)

end DCH.Merger.Physical.PaperReplace.GapCreate
