module

public import DCH.Merger.Machine.BridgeRayTrace

/-! Read either vertical endpoint from its physical source header and
decide its directed equality against the other source. Empty inputs and
singleton tips follow the same program. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice CertificateDifference Overlay
open scoped Classical

def tipOf (xs : List Cell) (left : Bool) := if left then xs.head? else xs.getLast?
def endField (left : Bool) : Fin 9 := if left then 1 else 8

def ends (roofOwner left : Bool) : Code := .seq (load (header (!roofOwner)) (endField left) 36) (load (header roofOwner) 1 22)
def clearFlag : Code := assign (.clear 18)
def probe (roofOwner left : Bool) : Routine R F :=
  .seq 5 ((ends roofOwner left).code 5) <| .branch (.equal 36 5) (clearFlag.code 5)
    (.branch (.equal 22 5) (clearFlag.code 5) track)

def overhead (roofOwner left : Bool) := (ends roofOwner left).cost+5
def scanTime (roof tip : List Cell) (left : Bool) :=
  ((tipOf tip left).map (fun c => traceCost c roof)).getD 0

def report (roof tip : List Cell) (left : Bool) := (tipOf tip left).bind (found roof)
def held (k : Reg) := frame k ∧ k≠36

theorem endpoint_read {h : Storage} {root xs} (thread : Thread h root xs) (left : Bool) :
    read h root (endField left)=some (word (tipOf xs left)) := by
  cases left
  · exact thread.backward.1.trans (congrArg some (by simp [tipOf,word,nextAt,Function.comp_def]))
  · have hd : nextAt (xs.map Cell.addr) .nil=word xs.head? := by cases xs <;> rfl
    exact thread.forward.1.trans (congrArg some hd)

theorem probe_run (s : Mem) (roofOwner left : Bool) (xs : Bool→List Cell) (roots : Bool→ℕ)
    (threads : ∀ g,Thread s.heap (roots g) (xs g)) (headers : ∀ g,s.reg (header g)=.ptr (roots g))
    (nul : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    let roof := xs roofOwner
    let tip := xs (!roofOwner)
    ∃ t,(probe roofOwner left).Runs s t (overhead roofOwner left+scanTime roof tip left) s.size ∧ t.heap=s.heap ∧
      Ports t (report roof tip left) ∧ t.reg 36=word (tipOf tip left) ∧ ∀ k,held k → t.reg k=s.reg k := by
  let tip := tipOf (xs (!roofOwner)) left
  let u := s.put 36 (word tip)
  let v := u.put 22 (word (xs roofOwner).head?)
  have a : (load (header (!roofOwner)) (endField left) 36 : Code).exec s=some u := read_exec (headers _) (endpoint_read (threads _) left)
  have hroot : u.reg (header roofOwner)=.ptr (roots roofOwner) := (Function.update_of_ne (by cases roofOwner <;> decide : header roofOwner≠36) ..).trans (headers _)
  have b : (load (header roofOwner) 1 22 : Code).exec u=some v := read_exec (s:=u) hroot (endpoint_read (threads _) true)
  have rd : (ends roofOwner left).exec s=some v := by simp only [ends,Script.exec,a,Option.bind_some,b]
  have start := (Script.sound _ 5 rd).1
  have vr (k : Reg) (h : k≠22) (saf : k≠36) : v.reg k=s.reg k := (Function.update_of_ne h ..).trans (Function.update_of_ne saf ..)
  have regs (k) (h : held k) : v.reg k=s.reg k := vr _ (fun eq => h.1.2.1 (by simp [eq])) h.2
  let w := v.put 18 .nil
  have skip_ : (clearFlag.code 5).Runs v w clearFlag.cost v.size := (Script.sound _ 5 (show clearFlag.exec v=some w from rfl)).1
  have wk (k) (h : held k) : w.reg k=s.reg k := (Function.update_of_ne (fun eq => h.1.2.1 (by simp [eq])) ..).trans (regs k h)
  dsimp only
  cases e : tip with
  | none =>
    have wait_ : (Comparison.equal 36 5).target v=some true := by simp [Comparison.target,v,u,Store.put,e,word,nul]
    have call := Routine.seq_runs 5 start (Routine.branch_runs (P:=clearFlag.code 5) (Q:=Routine.branch (.equal 22 5) (clearFlag.code 5) track) wait_ skip_)
    refine ⟨w,call.mono (by simp only [overhead,clearFlag,assign,Script.cost];omega) (by simp [v,u,Store.size,Store.put]),rfl,?_,rfl,wk⟩
    simp only [report,←show tip=tipOf (xs (!roofOwner)) left from rfl,e,Option.bind_none,Ports,Option.map_none]
    exact ⟨rfl,by simp⟩
  | some q =>
    have go : (Comparison.equal 36 5).target v=some false := by simp [Comparison.target,v,u,Store.put,e,word,nul]
    have member : q∈xs (!roofOwner) := by
      cases left;exact List.mem_of_mem_getLast? e;exact List.mem_of_mem_head? e
    cases empty : xs roofOwner with
    | nil =>
      have wait_ : (Comparison.equal 22 5).target v=some true := by simp [Comparison.target,v,u,Store.put,empty,word,nul]
      have last := Routine.branch_runs (P:=clearFlag.code 5) (Q:=track) wait_ skip_
      have call := Routine.seq_runs 5 start (Routine.branch_runs (P:=clearFlag.code 5) (Q:=Routine.branch (.equal 22 5) (clearFlag.code 5) track) go last)
      exact ⟨w,call.mono (by simp [overhead,clearFlag,assign,Script.cost];omega) (by simp [v,u,Store.size,Store.put]),rfl,
        by simp [Ports,report,←show tip=tipOf _ left from rfl,e,found,bracket,word,w,Store.put],rfl,wk⟩
    | cons c cs =>
      have both : (Comparison.equal 22 5).target v=some false := by simp [Comparison.target,v,u,Store.put,empty,word,nul]
      have cur : v.reg 22=.ptr c.addr := by simp [v,Store.put,empty,word]
      have at_ : v.reg 36=.ptr q.addr := by simp [v,u,Store.put,e,word]
      obtain ⟨t,track_,heap,ports,tk⟩ := track_run v c cs q (empty ▸ (threads roofOwner).cells) cur at_
        (Chain.hasPayload (threads _).cells member) nul zero
      have last := Routine.branch_runs (P:=clearFlag.code 5) (Q:=track) both track_
      have call := Routine.seq_runs 5 start (Routine.branch_runs (P:=clearFlag.code 5) (Q:=Routine.branch (.equal 22 5) (clearFlag.code 5) track) go last)
      refine ⟨t,call.mono (by simp [overhead,scanTime,←show tip=tipOf _ left from rfl,e];omega)
        (by simp [v,u,Store.size,Store.put]),heap,by simpa only [report,←show tip=tipOf _ left from rfl,e,Option.bind_some,empty] using ports,
        (tk 36 (by unfold frame triSafe safe;decide)).trans rfl,fun k h => (tk k h.1).trans (regs k h)⟩

end DCH.Merger.Physical.BridgeCode.RayScan
