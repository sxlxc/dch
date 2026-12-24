module

public import DCH.Merger.Machine.BridgeCrossingGate

/-! A finite repair request from the homogeneous event stream either
returns immediately at the two public guards, or locates and installs
the true mixed edge from its original source threads. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.CrossingRoute
open PointerMachine FingerTree.Code SourceSplice CertificateDifference Overlay Set
open scoped Classical

def dispatch : Routine R F := .seq 5 (gate.code 5) (.branch (.equal 18 5) (.skip R F) install)

def toll := gate.cost+1+1
def movement (e : Option ExecutedSearch) := (e.map (fun w => prepare.cost+1+searchCost w.departed.length)).getD 0

theorem dispatch_run (s : Mem) (J : Inputs) (gp : NoThreeCollinear J.points) (ex : exclusive J)
    (p : Proposal) (stored : p.Stored s.heap) (row : s.reg 36=.ptr p.row) (zero : s.reg 19=.scalar 0) (nul : s.reg 5=.nil)
    (x : ℝ) (meet : p.edges.Meets x) (col : Column s.heap (p.row,x)) (xs : Bool→List Cell) (root : Bool→ℕ)
    (sources : ∀ g,Thread s.heap (root g) (xs g)) (points : ∀ g,(xs g).map Cell.point=UpperChain (J.side g).toFinset)
    (source : Sweep.SourcePair (xs false) (xs true) p) (headers : ∀ g,s.reg (header g)=.ptr (root g))
    (bank : Bool→List Saved) (saved : ∀ g,SavedRows s g (xs g) (bank g))
    (loc : Point→ℕ) (lookup : ∀ g,∀ c∈xs g,read s.heap c.addr 2=some (.ptr (loc c.point)))
    (alive : ∀ g,∀ c∈xs g,loc c.point∈s.heap.keys)
    (lo hi : Option Cell) (left : s.reg 1=word lo) (right : s.reg 3=word hi)
    (lv : ∀ c∈lo,HasPayload s.heap c) (rv : ∀ c∈hi,HasPayload s.heap c) :
    ∃ (t : Mem) (e : Option ExecutedSearch),dispatch.Runs s t (toll+movement e) s.size ∧
      (e.isSome ↔ activeTag (lo.map Cell.point) (hi.map Cell.point) (tagAt p x)) ∧
      (e=none → t.heap=s.heap) ∧
      ∀ w∈e, Assigned J (tagAt p x) w.finish ∧ Launched J bank w ∧
        t.heap=setField s.heap (loc w.finish.2) 5 (.ptr (loc w.finish.1)) ∧
        read t.heap (loc w.finish.2) 5=some (.ptr (loc w.finish.1)) := by
  obtain ⟨u,gate_,heap,flag,keep⟩ := gate_exec s p x lo hi col row left right nul lv rv
  have none_ := (keep 5 (by decide) (by decide) (by decide) (by decide)).trans nul
  have size : u.size=s.size := congrArg (fun h => h.keys.card) heap
  have check := (Script.sound _ 5 gate_).1
  by_cases yes : activeTag (lo.map Cell.point) (hi.map Cell.point) (tagAt p x)
  · have go : (Comparison.equal 18 5).target u=some false := by simp [Comparison.target,flag,yes,none_]
    have held (g f : Bool) := keep (headReg g f) (by cases g <;> cases f <;> decide) (by cases g <;> cases f <;> decide)
      (by cases g <;> cases f <;> decide) (by cases g <;> cases f <;> decide)
    have banks (g) : SavedRows u g (xs g) (bank g) := let r := saved g
      ⟨r.fits,r.live,r.sep,fun f => heap ▸ r.rows f,fun f => (held g f).trans (r.heads f)⟩
    obtain ⟨t,w,assigned,origin,call,after,read_⟩ := install_run u J gp ex p (heap ▸ stored)
      ((keep 36 (by decide) (by decide) (by decide) (by decide)).trans row)
      ((keep 19 (by decide) (by decide) (by decide) (by decide)).trans zero) x meet xs root
      (heap ▸ sources) points source (fun g => (keep _ (by cases g <;> decide) (by cases g <;> decide)
        (by cases g <;> decide) (by cases g <;> decide)).trans (headers g)) bank banks loc (heap ▸ lookup) (heap ▸ alive)
    have batch := Routine.seq_runs 5 check (Routine.branch_runs (P:=Routine.skip R F) (Q:=install) go call)
    exact ⟨t,some w,batch.mono (by simp [toll,movement,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]) (by simp [size]),
      by simp [yes],by simp,fun z h => Option.some.inj h ▸ ⟨assigned,origin,heap ▸ after,read_⟩⟩
  · have stop : (Comparison.equal 18 5).target u=some true := by simp [Comparison.target,flag,yes,none_]
    have run := Routine.seq_runs 5 check (Routine.branch_runs (P:=Routine.skip R F) (Q:=install) stop (Routine.skip_runs u))
    exact ⟨u,none,run.mono (by simp [toll,movement]) (by simp [size]),by simp [yes],fun _ => heap,by simp⟩

end DCH.Merger.Physical.BridgeCode.CrossingRoute
