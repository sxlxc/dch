module

public import DCH.Merger.Machine.HullRefresh
import Mathlib.Tactic

/-! End-to-end geometry and public-report suffix for two actual source
threads. This scan is linear in those source records; subsequent
certificate-local entries can replace the full geometric scan. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.HullRefresh
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice VisibleFlags
open scoped Classical

structure Restored (before after_ : Storage) (dir : ℕ) (loc : Point → ℕ) (seen : List Point) (I : Inputs)
    (left right : ℕ) (A B : List Cell) : Prop where
  leftSource : Thread after_ left A
  rightSource : Thread after_ right B
  size : after_.keys=before.keys
  reported : ∀ p∈I.visible, FingerTree.Code.read after_ (loc p) 2=some (.ptr (loc p))
  unchanged : ∀ a f, f≠5 → f≠6 → f≠7 → (f≠2 ∨ a∉I.visible.map loc) →
    FingerTree.Code.read after_ a f=FingerTree.Code.read before a f
  outside : ∀ i,i∉(A++B).map Cell.addr → i∉I.visible.map loc → ∀ f,
    FingerTree.Code.read after_ i f=FingerTree.Code.read before i f

set_option maxHeartbeats 4000000 in
theorem run (I : Inputs) (legal : I.Legal) (old : List Point) (loc : Point → ℕ)
    (A B : List Cell) (m : Memory) (dir left right : ℕ) (roots : Roots m dir left right A B)
    (pointsA : A.map Cell.point=I.left) (pointsB : B.map Cell.point=I.right)
    (unique : MergeMachine.Unique (A++B)) (stable : StableRows m.heap dir old loc (A++B)) (exists_ : I.visible≠[]) :
    ∃ r : CallResult program.machine.State, program.evaluates ⟨start,m.regs,m.heap⟩ r ∧
      r.output=(I.visible.filter fun p => decide (p∉old)).map loc ∧ r.state.reg 9=.ptr dir ∧
      Restored m.heap r.state.heap dir loc old I left right A B ∧
      r.time≤60*(A.length+B.length)+18*I.visible.length+33 ∧ r.peak≤m.heap.keys.card+r.output.length := by
  obtain ⟨n,fetch_,eq,hdA,hdB,zero,null⟩ := fetch_ m dir left right A B roots
  have ord (d : Bool) := (BaseChain.of_canonical (legal.side_canonical d)).increasing.imp (fun h=>h.le)
  obtain ⟨u,out,scan,keys,_,_,forward,top,sub,geometry,frame,unionRows⟩ := UnionScan.run_local A B n (eq ▸ roots.leftSource.cells)
    (eq ▸ roots.rightSource.cells) hdA hdB zero null unique (pointsA ▸ ord false) (pointsB ▸ ord true)
  have visible : out.map Cell.point=I.visible := by simpa only [pointsA,pointsB,Inputs.visible,Inputs.points] using geometry
  have outNe : out≠[] := fun e => exists_ (by rw [←visible,e]; rfl)
  obtain ⟨t,rev,revFrame,cur,_,acc,empty,backward,reverseRows⟩ := ReverseMachine.run_framed out u forward top
  have steady (a : ℕ) (f : Fin 9) (f5 : f≠5) (f6 : f≠6) (f7 : f≠7) :
      FingerTree.Code.read t.heap a f=FingerTree.Code.read m.heap a f :=
    (revFrame.2 a f f7).trans ((frame a f f5 f6).trans (eq ▸ rfl))
  have nd : (out.map Cell.point).Nodup := visible ▸ (upperChain_increasing I.points).imp (fun lt e => lt.ne (congrArg Prod.fst e))
  let R := VisibleFlags.row old loc
  let rs := (out.map R).reverse
  obtain ⟨valid,uniq,apart⟩ := prepareRows stable sub nd (fun i f cond => steady i f (by omega) (by omega) (by omega))
  have chains : Links t.heap 7 (rs.map Row.shell) .nil := by
    simpa [rs,R,VisibleFlags.row,List.map_map,Function.comp_def] using chain_fields backward
  have start_ : t.regs 0=nextAt (rs.map Row.shell) .nil := by
    rw [cur]
    have hd (l : List Cell) : nextAt (l.map Cell.addr) .nil=head l := by cases l <;> rfl
    simpa [rs,R,VisibleFlags.row,List.map_map,Function.comp_def] using (hd out.reverse).symm
  obtain ⟨v,ids,send,transferred,nodes,dirReg⟩ := VisibleFlags.run (code:=text_) (start:=start) rs dir t.heap valid chains uniq apart t []
    [] .nil (acc ▸ Nodes.nil) start_ empty
  have stoppedFetch := halt fetchSources (b:=1) rfl rfl n
  have p1 := Link.sequence_runs beginScan fetch_ scan stoppedFetch rfl rfl rfl
  have scanHalt : UnionScan.text_ (UnionScan.final_ u).pc=.halt := by
    change UnionScan.text_ (Link.right _ (entry ScanMachine.blocks 9))=.halt
    rw [UnionScan.text_,Link.right_code]
    have stop := halt ScanMachine.blocks (b:=9) rfl rfl u
    change UnionScan.scanCode (entry ScanMachine.blocks 9)=.halt at stop
    rw [stop]; rfl
  have firstStop : phase1 (Link.right _ (UnionScan.final_ u).pc)=.halt := by rw [phase1,Link.right_code,scanHalt]; rfl
  have p2 := Link.sequence_runs (entry ReverseMachine.blocks 0) p1 rev firstStop rfl rfl rfl
  have ar := halt ReverseMachine.blocks (b:=4) rfl rfl t
  change instruction ReverseMachine.blocks (entry ReverseMachine.blocks 4)=.halt at ar
  have secondStop : phase2 (Link.right _ (entry ReverseMachine.blocks 4))=.halt := by rw [phase2,Link.right_code,ar]; rfl
  have whole := Link.sequence_runs (entry VisibleFlags.blocks 0) p2 send secondStop rfl rfl rfl
  let last := Link.liftState text_ (Link.right _) (VisibleFlags.At 4 v)
  have stop := halt VisibleFlags.blocks (b:=4) rfl rfl v
  change instruction VisibleFlags.blocks (entry VisibleFlags.blocks 4)=.halt at stop
  have atEnd : program.machine.code last.pc=.halt := by change text_ (Link.right _ (entry VisibleFlags.blocks 4))=.halt; rw [text_,Link.right_code,stop]; rfl
  let ans := (I.visible.filter fun p => decide (p∉old)).map loc
  have reports : (ordered rs).reverse=ans := by
    simp only [rs,ordered,List.filter_reverse,List.map_reverse,List.reverse_reverse]
    exact (VisibleFlags.reports old loc out).trans (visible ▸ rfl)
  have ks : t.heap.keys=m.heap.keys := revFrame.1.symm.trans (keys.trans (eq ▸ rfl))
  have outLen : out.length=I.visible.length := by simpa using congrArg List.length visible
  have rsLen : rs.length=out.length := by simp [rs]
  have repLen : (ordered rs).length=ans.length := by simpa using congrArg List.length reports
  have bounded : Trace program.machine ⟨start,m.regs,m.heap⟩ last (60*(A.length+B.length)+18*I.visible.length+33)
      (m.heap.keys.card+ans.length) := by
    apply whole.weaken
    · omega
    · change max (max (max (max (max (max m.heap.keys.card n.heap.keys.card) n.heap.keys.card) u.heap.keys.card) u.heap.keys.card) t.heap.keys.card)
        (t.heap.keys.card+(ordered rs).length)≤_
      rw [ks,keys,eq,repLen]; omega
  obtain ⟨c,time,peak⟩ := bounded.call atEnd
  let kept := marked t.heap rs
  let r : CallResult program.machine.State := ⟨{last with heap:=kept},ans,c.time,c.space⟩
  have idHandles : (rs.map Row.handle)= (I.visible.map loc).reverse := by simp [rs,R,VisibleFlags.row,←visible,List.map_map,Function.comp_def]
  have read_ (a : ℕ) (f : Fin 9) (f5 : f≠5) (f6 : f≠6) (f7 : f≠7) (keep : f≠2 ∨ a∉I.visible.map loc) :
      FingerTree.Code.read kept a f=FingerTree.Code.read m.heap a f := by
    have ok : f≠2 ∨ a∉rs.map Row.handle := keep.imp_right (fun no => by rw [idHandles,List.mem_reverse]; exact no)
    exact (marked_read (fun r hr => valid.live hr) a f ok).trans (steady a f f5 f6 f7)
  have preserves (a : ℕ) (f : Fin 9) (small : f=0 ∨ f=1 ∨ f=8) := read_ a f (by omega) (by omega) (by omega) (.inl (by omega))
  have post : Restored m.heap kept dir loc old I left right A B := by
    refine ⟨VisibleFlags.Thread.copy roots.leftSource preserves,VisibleFlags.Thread.copy roots.rightSource preserves,(mark_keys ..).trans ks,?_,read_,?kept⟩
    case kept =>
      intro i away notHandle f
      have miss : i∉out.map Cell.addr := fun mem => by
        obtain ⟨q,hq,addr⟩ := List.mem_map.mp mem
        exact away (addr ▸ List.mem_map_of_mem (sub hq))
      have same : t.heap.lookup i=m.heap.lookup i := (reverseRows i miss).trans ((unionRows i away).trans (congrArg (Finmap.lookup i) eq))
      have keep : i∉rs.map Row.handle := by rwa [idHandles,List.mem_reverse]
      exact (marked_read (fun r hr => valid.live hr) i f (.inr keep)).trans (by simp [FingerTree.Code.read,same])
    intro p hp
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (visible ▸ hp)
    exact mark_all dir t.heap rs valid uniq apart (R z) (List.mem_reverse.mpr (List.mem_map_of_mem hz))
  refine ⟨r,⟨last,c,⟨ids,?_,transferred.nodup,?_⟩,rfl,rfl⟩,rfl,?_,post,time,peak⟩
  · change Nodes program v.heap (v.regs 2) ids ans
    simpa only [reports,List.append_nil] using nodes
  · change {last with heap:=kept}={last with heap:=ids.foldl _ v.heap}
    rw [transferred.erase]
  · change v.regs 9=.ptr dir
    simpa [rs,outNe] using dirReg

end DCH.Merger.Physical.HullRefresh
