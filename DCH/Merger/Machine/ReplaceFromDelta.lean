module

public import DCH.Merger.Machine.ReplaceQueueReport

/-! A single pointer-machine continuation from the marked equality
difference to the ordered public return. The prefix is charged once.
This includes both incident slots, all four boundary rays, every bridge
search, all three kinds of releases and the endpoint-index replay. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

def appendQueue (d : Bool) (P : Routine Width F) : Routine Width F :=
  .seq 5 (.seq 5 (.seq 5 (.seq 5 P ((dispatchQueue d).bank (R+R))) (drainQueue d)) (liftRoutine publishQueue)) (liftRoutine reportProgram)

def queueConstant (csp : ℕ) :=
  dispatchConstant + fixedCost 4 + 20*perTicket 4 + 21*searchCost 0 + (csp+20)*potentialScale +
    198 + FiniteQueue.mark.cost + 20*indexStep + reportCost 0 + (emitCost+2+(rowStep.cost+2))

private theorem sum_queue (a b c scale fixed previous next dispatch pay mark step report unit n m qs k work total : ℕ)
    (send : pay≤dispatch*(1+n)) (count : qs≤2*n+20)
    (search : k+next≤fixed+(2*n+20)*a+(2*n+21)*b+(previous+n*(c+4)+16)*scale+190)
    (cost : total≤work+1+pay+1+k+1+(mark+4+step*qs)+1+(report+m*unit)) :
    total+next≤work+previous*scale+
      (dispatch+fixed+20*a+21*b+(c+20)*scale+198+mark+20*step+report+unit)*(1+n+m) := by
  let C := dispatch+fixed+20*a+21*b+(c+20)*scale+198+mark+20*step+report+unit
  have per : dispatch+2*a+2*b+(c+4)*scale+2*step≤C := by dsimp [C];simp only [Nat.add_mul];omega
  have ret : unit≤C := by dsimp [C];omega
  have base : dispatch+fixed+20*a+21*b+16*scale+198+mark+20*step+report≤C := by dsimp [C];rw [Nat.add_mul];omega
  have ncost := Nat.mul_le_mul_left n per
  have mcost := Nat.mul_le_mul_left m ret
  have visits := Nat.mul_le_mul_left step count
  change total+next≤work+previous*scale+C*(1+n+m)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_comm C n,Nat.mul_comm C m]
  nlinarith only [base,ncost,mcost,visits,send,search,cost]

variable {s u y z : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old now : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room} {qs : List Ticket}
  {arg : ent.DispatchInput s dir addr old lost born} {run : arg.Result u qs now}
  {done_ : run.Drained y} {dest : Tagged→ℕ} {published : done_.Reindexed z dest}
local notation "ctx_" => ent.scheduledContext old lost
local notation "drop_" => discarded post prior (Context.retiredIds ctx_)
local notation "active" => activeRows root l r (post.chain false) (post.chain true) post.loc

/-- The heap is the one returned by the public program. The intermediate
heaps witness the actual search histories and index writes for use when
restoring the rest of the private certificate. -/
structure BridgeEntry.DispatchInput.Returned (arg : ent.DispatchInput s dir addr old lost born)
    (h : Storage) : Prop where
  entry : EntryImage h (J) post.loc post.chain
  hidden : HiddenClear h (J) post.loc
  indexed : ∃regs : Fin 10→Word,Indexed ⟨regs,h⟩ (J) root l r (post.chain false) (post.chain true) post.loc
  retained : h.keys.card+(I.eventSet \ (J).eventSet).card+5+(bankIds post.bank).length≤s.size+4
  trace : ∃(u y z : Mem) (qs : List Ticket) (now : Ray→Option RayRow) (dest : Tagged→ℕ)
    (run : arg.Result u qs now) (done_ : run.Drained y) (index : done_.Reindexed z dest),index.Returned h

set_option maxRecDepth 2048 in
theorem BridgeEntry.DispatchInput.evaluation (arg : ent.DispatchInput s dir addr old lost born) {regs}
    (table : SharedHandle.Creation.Ready ⟨regs,was⟩ I root l r A B es)
    (legal : LegalReplace I d p L) (gone : p∉(J).points) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (prev : Incoming was I (locate es)) (hidden : HiddenClear was I (locate es))
    (atlas : Atlas I (fun g => cells g A B)) (arcs : atlas.Stored was (locate es) prior)
    (private_ : ∀q∈(A++B).map Cell.point,∀g,prior q g∉footprint root l r A B es)
    (unique : ∀q∈(A++B).map Cell.point,∀x∈(A++B).map Cell.point,∀f g,prior q f=prior x g → q=x ∧ f=g)
    (shown : Doubly was (I.visible.map post.loc))
    (sel next : Finset Point) (keep : PreservesSelections I (J) sel next) (csp : ℕ)
    (inner : Reg→Word) (outer : Fin (R+R)→Word) (P : Routine Width F) (start : WorkingStore) {work peak}
    (prefix_ : P.Runs start ((s.extend inner).extend outer) work peak) :
    let Q := appendQueue d P
    ∃res : CallResult (wideInterface Q).machine.State,
      (wideInterface Q).evaluates (Q.state Q.first start) res ∧ res.output=(I.report (J)).map post.loc ∧
      arg.Returned res.state.heap ∧ (∀q∈I.visible,q∈(J).visible → post.loc q=locate es q) ∧
      res.time+bridgePotential (J) next csp*potentialScale≤work+bridgePotential I sel csp*potentialScale+
        queueConstant csp*(1+L.length+res.output.length) ∧ res.peak≤max peak (s.size+4+res.output.length) := by
  dsimp only [appendQueue]
  have layout := ent.retirement_facts table legal gone atlas arcs private_ unique
  obtain ⟨u,tmp,qs,now,dispatch,ran⟩ := arg.run table legal gp gp' ex ex' atlas arcs private_ layout inner
  obtain ⟨y,b,tmp',k,search,done_,charge⟩ :=
    ran.drain table legal gone gp gp' ex ex' prev hidden atlas arcs private_ layout sel next keep csp tmp outer
  obtain ⟨z,dest,publish,index⟩ := done_.publish table legal gp gp' ex ex' layout atlas arcs private_
  obtain ⟨rpt,ev,out,returned,tm,pk⟩ := index.report legal gone layout shown
  have first := Routine.seq_runs (5 : Fin Width) prefix_ ((dispatchQueue d).bank_runs outer dispatch)
  have all_ := Routine.seq_runs (5 : Fin Width) (Routine.seq_runs (5 : Fin Width) first search) (lift_routine publish b tmp')
  obtain ⟨res,full,values,heap,work_,peak_⟩ := wide_return all_ ev
  have actual := values.trans out
  have len : res.output.length=(I.report (J)).length := by rw [actual,List.length_map]
  have space : z.size=y.size := congrArg Finset.card index.keys
  have stored := done_.size
  have allocated := ran.size
  have retained : rpt.state.heap.keys.card+(I.eventSet \ (J).eventSet).card+5+(bankIds post.bank).length≤s.size+4 := by
    have card : rpt.state.heap.keys.card=y.size := congrArg Finset.card (returned.keys.trans index.keys)
    rw [card]
    exact stored.le.trans allocated
  have final : arg.Returned rpt.state.heap := ⟨returned.entry,returned.hidden,returned.indexed,retained,u,y,z,qs,now,dest,ran,done_,index,returned⟩
  refine ⟨res,full,actual,heap ▸ final,fun q m _ => post.stable q m,?_,?_⟩
  · rw [len]
    have bill := work_.trans (Nat.add_le_add_left tm _)
    unfold drainBudget at charge
    unfold indexWork at bill
    unfold queueConstant
    have bound := sum_queue (perTicket 4) (searchCost 0) csp potentialScale (fixedCost 4) (bridgePotential I sel csp)
      (bridgePotential (J) next csp*potentialScale) dispatchConstant (dispatchWork d L.length) FiniteQueue.mark.cost indexStep
      (reportCost 0) (emitCost+2+(rowStep.cost+2)) L.length (I.report (J)).length qs.length k work res.time
      (dispatch_linear d _) (ran.ticket_count table.legal legal gp gp' ex ex') charge bill
    exact bound
  · rw [len]
    exact peak_.trans (by omega)

end DCH.Merger.Physical.PaperReplace
