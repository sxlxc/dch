module

public import DCH.Merger.Machine.BridgeRequestHeap

/-! Drain a native field-four request queue. Each row carries a positive
homogeneous column and the four source shells. The caller's registers
survive each bridge walk so the same program can advance to the next
request, including after a successful public partner write. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.FiniteQueue
open PointerMachine FingerTree.Code SourceSplice CertificateDifference RequestHeap Overlay
open scoped Classical

structure Ticket where
  proposal : Proposal
  x : ℝ

def Ticket.id (q : Ticket) := q.proposal.row
def Ticket.tagged (q : Ticket) := CrossingRoute.tagAt q.proposal q.x
def ids (qs : List Ticket) := qs.map Ticket.id

structure Ticket.Valid (q : Ticket) (W : World) (J : Inputs) (h : Storage) : Prop where
  stored : q.proposal.Stored h
  meet : q.proposal.edges.Meets q.x
  column : Column h (q.id,q.x)
  source : Sweep.SourcePair (W.xs false) (W.xs true) q.proposal
  private_ : ∀ p∈upperVertices J.points,q.id≠W.loc p

def Fired (W : World) (J : Inputs) (q : Ticket) (o : Option ExecutedSearch) :=
  (o.isSome ↔ activeTag (W.lo.map Cell.point) (W.hi.map Cell.point) q.tagged) ∧
  ∀ w∈o,Assigned J q.tagged w.finish ∧ Launched J W.bank w

theorem Ticket.Valid.lift {q : Ticket} {W J h} (v : q.Valid W J h) {o : Option ExecutedSearch}
    (known : ∀ w∈o,w.finish.2∈upperVertices J.points) : q.Valid W J (commit W.loc h o) := by
  have same := commit_frame W.loc h o
  obtain ⟨d,pos,num,den⟩ := v.column
  exact ⟨RequestHeap.stored same (commit_read 5 (fun w m => v.private_ _ (known w m))) v.stored,v.meet,
    ⟨d,pos,(same.2 _ 0 (by decide)).trans num,(same.2 _ 7 (by decide)).trans den⟩,v.source,v.private_⟩

def writeAll (W : World) (h : Storage) (os : List (Option ExecutedSearch)) := os.foldl (commit W.loc) h

abbrev sizeR := R+R
def mark : Code := .branch (.equal 36 5) (set 37 0) (set 37 1)
def next : Code := .seq (load 36 4 36) mark
def step : Routine sizeR F := .seq 5 (Caller.scopedCall CrossingRoute.dispatch 5) ((next.code 5).bank R)
def loop_ : Routine sizeR F := .repeatWhile (.less 19 37) 5 step
def code : Routine sizeR F := .seq 5 ((mark.code 5).bank R) loop_

def bit (qs : List Ticket) : ℝ := if qs=[] then 0 else 1
def each := Caller.allowance R F+CrossingRoute.toll+next.cost+3
def cost (os : List (Option ExecutedSearch)) := each*os.length+(os.map CrossingRoute.movement).sum+1

theorem mark_exec (s : Mem) (qs : List Ticket) (nul : s.reg 5=.nil) (ptr : s.reg 36=nextAt (ids qs) .nil) :
    mark.exec s=some (s.put 37 (.scalar (bit qs))) := by
  cases qs <;> simp [mark,Script.exec,Comparison.target,ptr,nul,ids,nextAt,bit,set,assign,Atom.exec,Assignment.eval]

theorem loop_run (s : Mem) (extra : Reg→Word) (W : World) (J : Inputs) (gp : NoThreeCollinear J.points) (dis : exclusive J)
    (pts : ∀ g,(W.xs g).map Cell.point=UpperChain (J.side g).toFinset)
    (qs : List Ticket) (ready : W.Ready s) (valid : ∀ q∈qs,q.Valid W J s.heap) (links : Links s.heap 4 (ids qs) .nil)
    (cur : s.reg 36=nextAt (ids qs) .nil) (flag : s.reg 37=.scalar (bit qs)) :
    ∃ (t : Mem) (bank : Reg→Word) (os : List (Option ExecutedSearch)),
      loop_.Runs (s.extend extra) (t.extend bank) (cost os) s.size ∧ List.Forall₂ (Fired W J) qs os ∧
      t.heap=writeAll W s.heap os ∧ W.Ready t ∧ t.reg 36=.nil ∧ ∀ i,stableReg i → t.reg i=s.reg i := by
  induction qs generalizing s extra with
  | nil =>
    have no : (Comparison.less 19 37).target (s.extend extra)=some false := by
      change (Comparison.less 19 37).target s=some false;simp [Comparison.target,ready.zero,flag,bit]
    exact ⟨s,extra,[],(Routine.while_done no).mono (by simp [cost]) le_rfl,.nil,rfl,ready,cur,fun _ _ => rfl⟩
  | cons q qs ih =>
    let v := valid q List.mem_cons_self
    have row : s.reg 36=.ptr q.id := cur
    obtain ⟨t,o,run,active,skip_,out⟩ := CrossingRoute.dispatch_run s J gp dis q.proposal v.stored row ready.zero ready.nul q.x v.meet v.column W.xs W.roots
      ready.threads pts v.source ready.headers W.bank ready.banks W.loc ready.lookup ready.alive W.lo W.hi ready.gl ready.gh ready.lv ready.hv
    have fired : Fired W J q o := ⟨active,fun w m => ⟨(out w m).1,(out w m).2.1⟩⟩
    have pub (w : ExecutedSearch) (m : w∈o) := (out w m).1.1.2.1
    have heap : t.heap=commit W.loc s.heap o := by cases h : o with
      | none => exact skip_ h
      | some w => exact (out w h).2.2.1
    let u : Mem := ⟨s.reg,t.heap⟩
    let b := u.put 36 (nextAt (ids qs) .nil)
    let n := b.put 37 (.scalar (bit qs))
    have saved := Caller.scoped_run CrossingRoute.dispatch 5 extra run
    have same : Preserves s.heap u.heap 5 := heap ▸ commit_frame W.loc s.heap o
    have read_ : (load 36 4 36 : Code).exec u=some b := read_exec row ((same.2 _ 4 (by decide)).trans links.1)
    have check := mark_exec b qs ready.nul rfl
    have shift : next.exec u=some n := by simp only [next,Script.exec,read_,Option.bind_some];exact check
    have inc := (next.code 5).bank_runs s.reg (Script.sound _ 5 shift).1
    have body := Routine.seq_runs (5 : Fin sizeR) saved inc
    have regs (i : Reg) (h : stableReg i) : n.reg i=s.reg i := by
      simp only [stableReg,List.mem_cons,not_or] at h;simp [n,b,u,Store.put,h]
    have nextReady := ready.lift (t:=n) same regs
    have rem_ (j : Ticket) (m : j∈qs) : j.Valid W J n.heap := heap ▸ (valid j (.tail _ m)).lift pub
    have links' : Links n.heap 4 (ids qs) .nil := links.2.copy fun a _ => same.2 a 4 (by decide)
    obtain ⟨z,bank,os,rest,events,writes,final_,gone,keep⟩ := ih n s.reg nextReady rem_ links' rfl rfl
    have yes : (Comparison.less 19 37).target (s.extend extra)=some true := by
      change (Comparison.less 19 37).target s=some true;norm_num [Comparison.target,ready.zero,flag,bit]
    have now := Routine.while_step (body:=step) (reg:=5) yes body rest
    have sz : u.size=s.size := congrArg Finset.card same.1.symm
    refine ⟨z,bank,o::os,now.mono ?_ ?_,.cons fired events,?_,final_,gone,fun i h => (keep i h).trans (regs i h)⟩
    · simp only [cost,List.length_cons,List.map_cons,List.sum_cons,each,Nat.mul_add,Nat.mul_one];omega
    · change max (max s.size (max s.size u.size)) (max n.size n.size)≤s.size;change max (max s.size (max s.size u.size)) (max u.size u.size)≤s.size;simp [sz]
    · change z.heap=writeAll W (commit W.loc s.heap o) os;exact heap ▸ writes

theorem drain (s : Mem) (extra : Reg→Word) (W : World) (J : Inputs) (gp : NoThreeCollinear J.points) (dis : exclusive J)
    (pts : ∀ g,(W.xs g).map Cell.point=UpperChain (J.side g).toFinset) (qs : List Ticket)
    (ready : W.Ready s) (valid : ∀ q∈qs,q.Valid W J s.heap) (links : Links s.heap 4 (ids qs) .nil)
    (cur : s.reg 36=nextAt (ids qs) .nil) :
    ∃ (t : Mem) (bank : Reg→Word) (os : List (Option ExecutedSearch)),
      code.Runs (s.extend extra) (t.extend bank) (mark.cost+1+cost os) s.size ∧ List.Forall₂ (Fired W J) qs os ∧
      t.heap=writeAll W s.heap os ∧ W.Ready t ∧ t.reg 36=.nil ∧ ∀ i,stableReg i → t.reg i=s.reg i := by
  let u := s.put 37 (.scalar (bit qs))
  have act := (mark.code 5).bank_runs extra (Script.sound _ 5 (mark_exec s qs ready.nul cur)).1
  have held (i : Reg) (h : stableReg i) : u.reg i=s.reg i := Function.update_of_ne (fun eq => h (by simp [eq])) ..
  obtain ⟨t,b,os,run,rows,wrote,next_,empty,regs⟩ := loop_run u extra W J gp dis pts qs (ready.lift (Preserves.refl _ 5) held) valid links cur rfl
  exact ⟨t,b,os,(Routine.seq_runs (5 : Fin sizeR) act run).mono le_rfl (by change max s.size s.size≤s.size;simp),rows,wrote,next_,empty,
    fun i h => (regs i h).trans (held i h)⟩

end DCH.Merger.Physical.BridgeCode.FiniteQueue
