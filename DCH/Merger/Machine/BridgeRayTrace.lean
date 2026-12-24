module

public import DCH.Merger.Machine.BridgeRayTest

/-! From a vertical endpoint and a cursor on the opposite source,
perform the bounded prefix scan and the height test. A failed ray is
reported by a null word. A successful ray keeps all three source shells. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice CertificateDifference Overlay
open scoped Classical

def start : Code := .seq (getX 36 30) (set 37 1)
def track : Routine R F := .seq 5 (start.code 5) <|
  .seq 5 loop (.branch (.equal 18 5) (.skip R F) (test.code 5))

def traceCost (tip : Cell) (xs : List Cell) := start.cost+1+cost tip.point.1 xs+1+test.cost+1
def frame (k : Reg) := triSafe k ∧ safe k ∧ k≠37

theorem track_run (s : Mem) (a : Cell) (as : List Cell) (tip : Cell) (source : Chain s.heap 1 (a::as))
    (cur : s.reg 22=.ptr a.addr) (ray : s.reg 36=.ptr tip.addr) (data : HasPayload s.heap tip)
    (nul : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃ t,track.Runs s t (traceCost tip (a::as)) s.size ∧ t.heap=s.heap ∧ Ports t (found (a::as) tip) ∧
      ∀ k,frame k → t.reg k=s.reg k := by
  let a0 := (s.put 30 (.ptr tip.base)).put 30 (.scalar tip.point.1)
  let u := a0.put 37 (.scalar 1)
  have x : (getX 36 30).exec s=some a0 := getX_exec data ray
  have init : start.exec s=some u := by rw [start,Script.exec,x,Option.bind_some];rfl
  have ur (k : Reg) (h : k≠30) (q : k≠37) : u.reg k=s.reg k := by simp [u,a0,Store.put,h,q]
  obtain ⟨v,scan,heap,port,regs⟩ := loop_run tip.point.1 a as u source cur rfl nul zero rfl
  have nilV := (regs 5 (by unfold safe;decide)).trans nul
  have zeroV := (regs 19 (by unfold safe;decide)).trans zero
  have rayV := (regs 36 (by unfold safe;decide)).trans ray
  have old (k : Reg) (fk : frame k) : v.reg k=s.reg k := (regs k fk.2.1).trans (ur k (fun e => fk.1.2 (by simp [e])) fk.2.2)
  have vsize : v.size=s.size := congrArg (fun h => h.keys.card) heap
  cases e : bracket tip.point.1 (a::as) with
  | none =>
    have stop : (Comparison.equal 18 5).target v=some true := by simp [Comparison.target,port.1,e,nilV,word]
    have last := Routine.branch_runs (P:=Routine.skip R F) (Q:=test.code 5) stop (Routine.skip_runs v)
    have action := Routine.seq_runs 5 (Script.sound _ 5 init).1 (Routine.seq_runs 5 scan last)
    exact ⟨v,action.mono (by simp [traceCost];omega) (by simp only [vsize,show u.size=s.size from rfl,max_self,le_refl]),
      heap,by simpa only [found,e,Option.filter_none] using (e ▸ port),old⟩
  | some pair =>
    obtain ⟨b,c⟩ := pair
    obtain ⟨lb,rc⟩ := port.2 _ _ e
    have go : (Comparison.equal 18 5).target v=some false := by simp [Comparison.target,port.1,e,nilV,word]
    have m := (bracket_sound _ _ e).1.members
    obtain ⟨t,eval,th,flag,held⟩ := test_exec v b c tip lb rc rayV (heap ▸ Chain.hasPayload source m.1)
      (heap ▸ Chain.hasPayload source m.2) (heap ▸ data) zeroV
    have last := Routine.branch_runs (P:=Routine.skip R F) (Q:=test.code 5) go (Script.sound _ 5 eval).1
    have action := Routine.seq_runs 5 (Script.sound _ 5 init).1 (Routine.seq_runs 5 scan last)
    refine ⟨t,action.mono (by simp [traceCost];omega) (by simp only [vsize,show u.size=s.size from rfl,max_self,le_refl]),
      th.trans heap,?_,fun k hk => (held k hk.1).trans (old k hk)⟩
    by_cases yes : above b c tip
    · simp only [found,e,Option.filter_some,decide_eq_true yes,ite_true,Ports,Option.map_some,word,Option.getD_some,Option.some.injEq,Prod.mk.injEq]
      exact ⟨by simpa [yes] using flag,fun y z ids => ids.1 ▸ ids.2 ▸ ⟨(held 22 (by unfold triSafe;decide)).trans lb,(held 23 (by unfold triSafe;decide)).trans rc⟩⟩
    · simpa [Ports,found,e,Option.filter_some,yes,word] using flag

end DCH.Merger.Physical.BridgeCode.RayScan
