module
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Next
import Mathlib.Tactic

/-! The physical loop leaves a decodable postfix forest on its third stack. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Decode
open TwoPhaseEngine TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

open Contact (Bank)

open GuardWindowBridge Schedule
variable {bottom : Word} {W : EdgeWindows S (discretize T H)} {more : List (Job S T H)}
  {events : List Event} {extra : Contact.Bank} {out : Triple} {after_ cost k limit : ℕ}
  {q : PayloadQuery j.state j.a j.d}


variable {pending : List SiteData} {later : List Event} {input : Triple}

variable {m : ℕ}

private theorem loop (data : ScanData x sd τ h S T H loc)
    (access : Contact.AccessPath x (!sd) h τ T H loc)
    (exactRows : PinnedLane.Explicit x h (!sd))
    (init : ScanFrame base input js [] events) (room : Space m js [])
    (cap : peak base m + 9 * probes js + 9 ≤ limit) (inc : Seed.Contains h base)
    (prep : PreparedJobs x sd τ js) (active : PresentJobs x sd τ h (primaryState input) js)
    (search : Bool → Update.Query)
    (head : input.reg (primary (slot (Emit.source 3))) = headE events)
    (done : List SiteData) :
    ∃ out ys freshE results ops work os batch total,
      markedLoop.Runs input out work limit ∧ Halt out ∧ out.reg (primary (slot (arg 9))) = .nil ∧
      Contact.Log out.heap (freshE ++ events) ∧ out.reg (primary (slot (Emit.source 3))) = headE (freshE ++ events) ∧
      Forest τ W js os results ∧ Emissions τ events (freshE ++ events) results ∧
      FrontRows τ done (ys ++ done) results ∧
      TreeBill.Trace (Refine.reserve js done) (archiveReserve (ys ++ done)) ops ∧
      (∀ op ∈ ops, op.2 = opFee) ∧ ops.length = js.length + 2*decisions results ∧
      ops.length ≤ probes js ∧ Priced ops.length results total ∧
      work = (ops.map Prod.fst).sum + total + 8*ops.length + 1 ∧
      Inventory x sd h base (link input) out freshE batch os ys ∧ os.length = ops.length := by
  generalize eq : probes js = n
  induction n using Nat.strong_induction_on generalizing js input done events base m with
  | h n ih =>
  cases js with
  | nil =>
    have reg := init.region
    have live := init.2.2.mono reg.keep
    obtain ⟨⟨s,a,b,_,rfl,lay⟩,_⟩ := init
    have size : (packScan s a b).size ≤ limit := by
      have le := room.size lay
      change s.size ≤ limit
      unfold peak at cap
      omega
    have zero : (packScan s a b).reg (primary (slot (arg 9))) = .nil :=
      (packScan.get ..).trans lay.2.2.2.2.2.1
    have halt : Halt (packScan s a b) := by
      rw [Halt,zero,packScan.get]
      exact lay.2.2.2.2.1
    refine ⟨_,[],[],[],[],1,[],[],0,(whileNeq_done halt).mono le_rfl size,halt,zero,live,head,
      .nil,.empty,.empty,?_,by simp,rfl,by simp,.empty,rfl,
      ⟨by simpa [footprint] using reg,rfl,by simp,by simp,True.intro,rfl,rfl,by simp,⟨rfl,by simp⟩,by simp⟩,rfl⟩
    simpa [Refine.reserve,archiveReserve] using TreeBill.Trace.nil (archiveReserve done)
  | cons j js =>
    obtain ⟨mid,k,fee,more,pending,later,frame,new,ids,o,step,ready,space,lt,ne,turn,bill⟩ :=
      nextTurn data access exactRows init room cap inc prep active search head W
    obtain ⟨room',cap'⟩ := step.capacity space cap lt
    have sub : Seed.Contains h frame := fun _ _ rd => step.grows.keep _ _ (inc _ _ rd)
    have init' : ScanFrame frame mid more [] later := ⟨step.next.1,by simp,step.next.2.2⟩
    obtain ⟨out,ys,freshE,rs,ops,work,os,batch,total,go,halt,zero,log,hd,hist,emitted,parked,
      tr,price,num,le,paid,pay,inventory,len⟩ :=
      ih _ (lt.trans_eq eq) init' room' cap' sub ready step.present step.head (pending ++ done) rfl
    obtain ⟨results,valid,cols,rows,count,charge⟩ := step.trace done _ _ _ hist emitted
    have run := whileNeq_step (show input.reg (primary (port 0)) ≠
      input.reg (primary (slot (arg 9))) from ne) turn go
    have same : freshE ++ new ++ events = freshE ++ later := by rw [List.append_assoc,step.eventsEq]
    refine ⟨out,ys ++ pending,freshE ++ new,results,(k,opFee)::ops,_,os ++ [o],batch ++ ids,fee+total,
      run.mono le_rfl ?_,halt,zero,by rwa [same],by rwa [same],valid,by rwa [same],
      by rw [List.append_assoc];exact rows _ parked,
      by rw [List.append_assoc];exact .cons (bill _) tr,?_,?_,?_,charge _ _ paid,?_,step.merge inventory,by simp [len]⟩
    · have := turn.output_size
      have := turn.input_size
      omega
    · rintro op m
      rcases List.mem_cons.mp m with rfl|m
      · rfl
      exact price op m
    · rw [List.length_cons,num,count,Nat.add_comm]
    · rw [List.length_cons];omega
    simp only [List.map_cons,List.length_cons,List.sum_cons] at pay ⊢
    omega

variable {initial : Triple} {jobs : List (Job S T H)} {prior : List Event}

/-- The same head worklist and heap limit as the scan without a decoder.
Marks consume one row on selections, where inversions would allocate nine. -/
theorem scanLoop_runs (data : ScanData x sd τ h S T H loc)
    (access : Contact.AccessPath x (!sd) h τ T H loc)
    (exactRows : PinnedLane.Explicit x h (!sd))
    (init : ScanFrame base initial jobs [] prior) (room : Space m jobs [])
    (cap : peak base m + 9 * probes jobs + 9 ≤ limit) (inc : Seed.Contains h base)
    (prep : PreparedJobs x sd τ jobs) (live : PresentJobs x sd τ h (primaryState initial) jobs)
    (search : Bool → Update.Query)
    (head : initial.reg (primary (slot (Emit.source 3))) = headE prior) :
    ∃ out ys fresh results ops work os batch total,
      markedLoop.Runs initial out work limit ∧ Halt out ∧ out.reg (primary (slot (arg 9))) = .nil ∧
      Contact.Log out.heap (fresh ++ prior) ∧ out.reg (primary (slot (Emit.source 3))) = headE (fresh ++ prior) ∧
      Forest τ W jobs os results ∧ Emissions τ prior (fresh ++ prior) results ∧
      FrontRows τ [] ys results ∧
      TreeBill.Trace (Refine.reserve jobs []) (archiveReserve ys) ops ∧
      (∀ op ∈ ops, op.2 = opFee) ∧ ops.length = jobs.length + 2*decisions results ∧
      ops.length ≤ probes jobs ∧ Priced ops.length results total ∧
      work = (ops.map Prod.fst).sum + total + 8*ops.length + 1 ∧
      Region out.heap base (fresh.flatMap eventRows ++ batch ++ os.filterMap Op.spare ++ ys.flatMap SiteData.ids) ∧
      2 * batch.length = 5 * fresh.length ∧ (∀ z ∈ ys, Clean out.heap z) ∧
      (∀ item ∈ fresh, DividerAt h out.heap item) ∧
      Reads out.heap (initial.reg (primary (slot (arg 3)))) os ∧
      out.reg (primary (slot (arg 3))) = top os (initial.reg (primary (slot (arg 3)))) ∧
      os.length = ops.length ∧ os.filterMap Op.parked = ys ∧ (os.map Op.addr).Nodup ∧
      (os.map Op.addr ⊆ batch ++ os.filterMap Op.spare ++ ys.flatMap SiteData.ids) ∧
      TwinRows x sd out.heap os batch := by
  obtain ⟨out,ys,freshE,results,ops,work,os,batch,total,run,halt,zero,log,hd,hist,emitted,parked,
    tr,price,num,le,paid,pay,inv,len⟩ :=
    loop (W:=W) data access exactRows init room cap inc prep live search head []
  rw [List.append_nil] at tr parked
  exact ⟨out,ys,freshE,results,ops,work,os,batch,total,run,halt,zero,log,hd,hist,emitted,parked,
    tr,price,num,le,paid,pay,inv.rows,inv.length,inv.clean,inv.dividers,inv.reads,inv.ptr,
    len,inv.parked,inv.unique,inv.subset,inv.twins⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Decode
