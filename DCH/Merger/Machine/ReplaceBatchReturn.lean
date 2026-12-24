module

public import DCH.Merger.Machine.ReplaceBatchRetire
public import DCH.Merger.Machine.ReplaceReleasedReport
public import DCH.Merger.Machine.ReplaceWideCall

/-! A scheduled overlapping-input repair runs through the public return.
The cost includes every finite and ray service, the gap, both release
phases and the transfer of the ordered report. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {dir l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L dir l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

def appendBatch (d : Bool) (f : Fin 9) (P : Routine Width F) : Routine Width F :=
  .seq 5 (.seq 5 (.seq 5 P (RepairBatch.replacement f)) (liftRoutine (Rooms.retireRooms d))) (liftRoutine reportProgram)

def batchConstant (f : Fin 9) (csp : ℕ) :=
  fixedCost f+20*perTicket f+21*searchCost 0+(csp+20)*potentialScale+reportCost 0+emitCost+rowStep.cost+24

private theorem batch_charge (a b c s fixed base unit n m prev next search total initial : ℕ)
    (phase : search+next≤fixed+(2*n+20)*a+(2*n+21)*b+(prev+n*(c+4)+16)*s)
    (actual : total≤ initial+search+20+base+m*unit) :
    total+next≤ initial+prev*s+(fixed+20*a+21*b+(c+20)*s+base+unit+20)*(1+n+m) := by
  let C := fixed+20*a+21*b+(c+20)*s+base+unit+20
  have constant : fixed+20*a+21*b+16*s+base+20≤C := by dsimp [C];rw [Nat.add_mul];omega
  have per : 2*a+2*b+(c+4)*s≤C := by dsimp [C];simp only [Nat.add_mul];omega
  have perReport : unit≤C := by dsimp [C];omega
  have ncharge := Nat.mul_le_mul_left n per
  have mcharge := Nat.mul_le_mul_left m perReport
  change total+next≤ initial+prev*s+C*(1+n+m)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_comm C n,Nat.mul_comm C m]
  nlinarith only [phase,actual,constant,ncharge,mcharge]

local notation "active" => activeRows dir l r (post.chain false) (post.chain true) post.loc

theorem BridgeEntry.batch_evaluation (ent : BridgeEntry post prior v room)
    {regs : Fin 10→Word} (old : Ready ⟨regs,was⟩ I dir l r A B es) (legal : LegalReplace I d p L)
    (gone : p∉(J).points) (oldGP : GeneralPosition I.points) (gp : GeneralPosition (J).points) (ex : exclusive I) (dis : exclusive J)
    (prev : Incoming was I (locate es)) (hidden : HiddenClear was I (locate es)) {W : Context}
    (loc : W.loc=post.loc) (bank : W.bank=post.bank) (rooms : W.room=room)
    (lo : W.lo.map Cell.point=post.guards.left.getLast?) (hi : W.hi.map Cell.point=post.guards.right.head?)
    (s : Mem) (inner : Reg→Word) (outer : Fin (R+R)→Word) {qs} (scheduled : Scheduled W I (J) p s qs)
    (layout : RepairBatch.Layout W I (J) qs) (prep : Prepared W I (J) p s)
    (past now : Ray→Option RayRow) (earlier : Correct I past) (current : Correct (J) now) (directory : ℕ)
    (rayLayout : RayScan.Layout W I (J) directory now) (apart : Between W (J) directory qs now)
    (rays : PhysicalRays W directory past now s) (requests_ : ∀i,RequestData W I (J) p s.heap i past now)
    (pivot : s.reg 0=.ptr (post.loc p)) (beforeWalk : ∀q∈(J).points,post.loc q∈s.heap.keys ∧
      read s.heap (post.loc q) 5=read (resetGuard v.heap post.loc post.guards.right) (post.loc q) 5)
    (sel next : Finset Point) (keep : PreservesSelections I (J) sel next) (csp : ℕ)
    (atlas : Atlas I (fun g => cells g A B)) (arcs : atlas.Stored was (locate es) prior)
    (private_ : ∀q∈(A++B).map Cell.point,∀g,prior q g∉footprint dir l r A B es)
    (unique : ∀q∈(A++B).map Cell.point,∀z∈(A++B).map Cell.point,∀f g,prior q f=prior z g → q=z ∧ f=g)
    (shown : Doubly was (I.visible.map post.loc))
    (ticketPrivate : ∀q∈qs,q.id∉active ∧ q.id∉post.retiredRows prior)
    (rayPrivate : ∀i,∀r∈now i,r.addr∉active ∧ r.addr∉post.retiredRows prior)
    (sourceFrame : ∀i∈active,∀f : Fin 9,f≠5 → f≠7 → read s.heap i f=read v.heap i f)
    (pivotFrame : ∀i∈post.pivotRows,∀f : Fin 9,f≠5 → read s.heap i f=read v.heap i f)
    (mate : read s.heap (prior p true) 3=read v.heap (prior p true) 3) (live : prior p false∈s.heap.keys)
    (ports : ∀i : Reg,i∈[0,1,2,3,5,16,17,19,49] → s.reg i=t.reg i)
    (P : Routine Width F) (start : WorkingStore) {work peak}
    (prefix_ : P.Runs start ((s.extend inner).extend outer) work peak) :
    let Q := appendBatch d W.link P
    ∃res : CallResult (wideInterface Q).machine.State,
      (wideInterface Q).evaluates (Q.state Q.first start) res ∧ res.output=(I.report (J)).map post.loc ∧
      EntryImage res.state.heap (J) post.loc post.chain ∧ HiddenClear res.state.heap (J) post.loc ∧
      (∃regs : Fin 10→Word,Indexed ⟨regs,res.state.heap⟩ (J) dir l r (post.chain false) (post.chain true) post.loc) ∧
      (∀q∈I.visible,q∈(J).visible → post.loc q=locate es q) ∧
      res.time+bridgePotential (J) next csp*potentialScale≤work+bridgePotential I sel csp*potentialScale+
        batchConstant W.link csp*(1+L.length+res.output.length) ∧
      res.peak≤max peak (s.size+res.output.length) ∧
      res.state.heap.keys.card+5+(bankIds post.bank).length=s.size ∧
      ∃h₁ h₂ h₃ fs rs job,History W (J) s.heap h₁ qs fs ∧ Results W I (J) p now h₁ h₂ allRays rs ∧
        GapResult W I (J) post.guards.right h₂ h₃ job ∧
        res.state.heap=applyEdits (eraseAll (eraseAll h₃ (bankIds post.bank)) (post.retiredRows prior)) (stitch
          (post.guards.left.getLast?.map post.loc) (post.guards.right.head?.map post.loc) ((I.report (J)).map post.loc)) := by
  dsimp only [appendBatch]
  obtain ⟨u,h,b,k,h₁,h₂,h₃,fs,rs,job,run,incoming,hidden',fin,ray,last,free,keys,kept,payment⟩ :=
    ent.search_batch old legal gone oldGP gp ex dis prev hidden loc bank rooms lo hi s inner outer scheduled layout prep past now earlier current
      directory rayLayout apart rays requests_ pivot beforeWalk sel next keep csp
  have issued (q) (m : q∈qs) := requested_current (scheduled.issued q m)
  have facts := ent.retirement_facts old legal gone atlas arcs private_ unique
  have port (i : Reg) (mi : i∈[0,1,2,3,5,16,17,19,49]) : u.reg i=t.reg i :=
    (kept i (by simp only [List.mem_cons,List.not_mem_nil,or_false] at mi;rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (ports i mi)
  obtain ⟨z,release,removed,size,regs',_⟩ := ent.retire_batch facts legal gp dis rooms fin ray last issued
    (fun q m => (ticketPrivate q m).2) (fun i r m => (rayPrivate i r m).2) pivotFrame mate live free keys (port _ (by decide)) (port _ (by decide))
  have fields := ent.batch_fields old legal gp dis rooms fin ray last issued (fun q m => (ticketPrivate q m).1)
    (fun i r m => (rayPrivate i r m).1) sourceFrame free
  have reportPort (i : Reg) (mi : i∈[1,2,3,5,16,17,19]) : z.reg i=t.reg i := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mi
    rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact (regs' _ (by decide)).trans (port _ (by decide))
  obtain ⟨rpt,ev,report,entry,clear_,tm,pk,tags,stitch_,indexed⟩ := post.released_report legal gone shown removed
    (post.released_rows old atlas arcs private_) fields reportPort incoming hidden'
  have all_ := Routine.seq_runs (5 : Fin Width) (Routine.seq_runs (5 : Fin Width) prefix_ run) (lift_routine release h b)
  obtain ⟨res,full,values,heap,work_,peak_⟩ := wide_return all_ ev
  have actual := values.trans report
  have len : res.output.length=(I.report (J)).length := by rw [actual,List.length_map]
  have banks : (bankIds post.bank).toFinset⊆s.heap.keys := bank ▸ saved_bank_live prep.scene.saved
  have cardinal := Finset.card_sdiff_add_card_eq_card banks
  rw [←keys,List.toFinset_card_of_nodup post.bypasses.1] at cardinal
  change u.size+_=s.size at cardinal
  refine ⟨res,full,actual,heap ▸ entry,heap ▸ clear_,heap ▸ indexed,fun q m _ => post.stable q m,?_,?_,?_,h₁,h₂,h₃,fs,rs,job,fin,ray,last,?_⟩
  · rw [len]
    have endCost : res.time≤work+k+20+reportCost 0+(I.report (J)).length*(emitCost+2+(rowStep.cost+2)) := by
      change res.time≤work+1+k+1+17+1+rpt.time at work_
      omega
    have paid := batch_charge (perTicket W.link) (searchCost 0) csp potentialScale (fixedCost W.link) (reportCost 0)
      (emitCost+2+(rowStep.cost+2)) L.length (I.report (J)).length (bridgePotential I sel csp) (bridgePotential (J) next csp*potentialScale)
      k res.time work payment endCost
    simpa only [batchConstant,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,show 24=2+(2+20) from rfl] using paid
  · rw [len]
    exact peak_.trans (max_le (max_le (max_le (le_max_left ..) ((Nat.le_add_right ..).trans (le_max_right ..)))
      (by apply le_trans _ (le_max_right ..);omega)) (pk.trans ((Nat.add_le_add_right (show z.size≤s.size by omega) _).trans (le_max_right ..))))
  · have sz := (congrArg (fun H : Storage => H.keys.card) heap).trans (congrArg Finset.card tags)
    change res.state.heap.keys.card=z.size at sz
    exact (congrArg (fun n => n+5+(bankIds post.bank).length) sz).trans ((congrArg (fun n => n+(bankIds post.bank).length) size).trans cardinal)
  · rw [heap,stitch_,removed,free]

end DCH.Merger.Physical.PaperReplace
