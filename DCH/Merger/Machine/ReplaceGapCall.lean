module

public import DCH.Merger.Machine.ReplaceReleasedReport
public import DCH.Merger.Machine.ReplaceWideCall

/-! On separated domains the old equality archive is empty. Execute the
entire FindBridge, retirement and reporting continuation after a charged
entry initialWork. All public postconditions refer to its single returned heap. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch
open scoped Classical

def appendGap (d : Bool) (P : Routine Width F) : Routine Width F :=
  .seq 5 (.seq 5 (.seq 5 P gapSearchPhase) (liftRoutine (Rooms.retireRooms d))) (liftRoutine reportProgram)

def gapConstant := gapPhaseCost 0+22+21*searchCost 0+20*gapScale+reportCost 0+emitCost+rowStep.cost+40

theorem charge_call (n m old new_ job k initialWork : ℕ) (phase : job+new_≤old+(2*n+21)*searchCost 0+(4*n+16)*gapScale)
    (work : k≤ initialWork+1+(gapPhaseCost n+job)+1+17+1+(reportCost 0+m*(emitCost+2+(rowStep.cost+2)))) :
    k+new_≤ initialWork+old+gapConstant*(1+n+m) := by
  have linear : gapPhaseCost n=gapPhaseCost 0+22*n := by simp only [gapPhaseCost,Nat.mul_zero];omega
  rw [linear] at work
  have const : gapPhaseCost 0+21*searchCost 0+16*gapScale+reportCost 0+20≤gapConstant := by unfold gapConstant;omega
  have per : 22+2*searchCost 0+4*gapScale≤gapConstant := by unfold gapConstant;omega
  have pub : emitCost+2+(rowStep.cost+2)≤gapConstant := by unfold gapConstant;omega
  have charged := Nat.mul_le_mul_left n per
  have reported := Nat.mul_le_mul_left m pub
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_comm gapConstant n,Nat.mul_comm gapConstant m]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at phase charged reported work
  nlinarith only [phase,charged,reported,work,const]

variable {was h : Storage} {t : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {dir l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L dir l r A B es xs slots} {prior : Point→Bool→ℕ}

structure GapReturn (post : SplicePost was t I d p L dir l r A B es xs slots)
    (raw : Bool→Option Data) (prior : Point→Bool→ℕ) (h : Storage) where
  prepared : Mem
  room : Point→Bool→ℕ
  entry : BridgeEntry post prior prepared room
  marks : CutMarks was prepared.heap A B p raw prior room
  job : Option ExecutedSearch
  searched : Storage
  gap : GapResult entry.gapContext I (I.replace d p L) post.guards.right (resetGuard prepared.heap post.loc post.guards.right) searched job
  published : Mem
  publicHeap : published.heap=eraseAll (eraseAll searched (bankIds post.bank)) (post.retiredRows prior)
  safe : ∀q∈(post.chain false++post.chain true).map Cell.point,∀g,room q g∉post.retiredRows prior
  stitched : h=applyEdits published.heap (stitch (post.guards.left.getLast?.map post.loc)
    (post.guards.right.head?.map post.loc) ((I.report (I.replace d p L)).map post.loc))
  hidden : HiddenClear h (I.replace d p L) post.loc
  indexed : ∃regs : Fin 10→Word,Indexed ⟨regs,h⟩ (I.replace d p L) dir l r (post.chain false) (post.chain true) post.loc

theorem SplicePost.gap_evaluation (post : SplicePost was t I d p L dir l r A B es xs slots)
    {regs : Fin 10→Word} (old : Ready ⟨regs,was⟩ I dir l r A B es) (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (I.replace d p L).points)
    (dis : exclusive I) (dis' : exclusive (I.replace d p L)) (noOld : I.eventSet=∅) (noNew : (I.replace d p L).eventSet=∅)
    (atlas : Atlas I (fun g => cells g A B)) (arcs : atlas.Stored was (locate es) prior)
    (private_ : ∀q∈(A++B).map Cell.point,∀f,prior q f∉footprint dir l r A B es)
    (uniq : ∀q∈(A++B).map Cell.point,∀z∈(A++B).map Cell.point,∀f g,prior q f=prior z g → q=z ∧ f=g)
    (prev : Incoming was I (locate es)) (hidden : HiddenClear was I (locate es)) (shown : Doubly was (I.visible.map post.loc))
    (P : Routine Width F) (start : WorkingStore) (inner : Reg→Word) (outer : Fin (R+R)→Word) {work peak}
    (prefix_ : P.Runs start ((t.extend inner).extend outer) work peak) :
    let W := appendGap d P
    let J := I.replace d p L
    ∃res : CallResult (wideInterface W).machine.State,
      (wideInterface W).evaluates (W.state W.first start) res ∧ res.output=(I.report J).map post.loc ∧
      EntryImage res.state.heap J post.loc post.chain ∧ Nonempty (GapReturn post (atlas.data p) prior res.state.heap) ∧
      res.time+gapPotential J≤work+gapPotential I+gapConstant*(1+L.length+res.output.length) ∧
      res.peak≤max peak (t.size+2*L.length+res.output.length) ∧
      res.state.heap.keys.card+5+(bankIds post.bank).length=t.size+2*L.length := by
  let J := I.replace d p L
  obtain ⟨v,room,ent,u,k,hi,tmp,job,search,marks,out,erase,_,ports,charge⟩ :=
    post.search_gap old legal gone oldGP newGP dis dis' noOld atlas arcs private_ uniq inner outer
  obtain ⟨z,release,free,size,regs',safe⟩ := ent.retire_gap old legal gone atlas arcs private_ uniq out erase ports
  have fields := ent.gap_fields out erase old
  obtain ⟨routing,hidden'⟩ := ent.gap_routing old legal gone newGP dis' noNew prev hidden out erase
  obtain ⟨rpt,ev,report,entry,clean,tm,pk,keys,stitch_,index⟩ := post.released_report legal gone shown free
    (post.released_rows old atlas arcs private_) fields (fun i m =>
      (regs' _ (by simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
      (ports _ (by simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) routing hidden'
  have initialWork := Routine.seq_runs (5 : Fin Width) (Routine.seq_runs (5 : Fin Width) prefix_ search) (lift_routine release hi tmp)
  obtain ⟨res,full,rep,heap',runTime,runPeak⟩ := wide_return initialWork ev
  have vals := rep.trans report
  have jp : u.size≤t.size+2*L.length := search.output_size
  have len : res.output.length=(I.report J).length := by rw [vals,List.length_map]
  refine ⟨res,full,vals,heap' ▸ entry,⟨v,room,ent,marks,job,k,out,z,free.trans (congrArg (fun h => eraseAll h _) erase),safe,
    heap'.trans stitch_,heap' ▸ clean,heap' ▸ index⟩,?_,?_,?_⟩
  · rw [len];apply charge_call _ _ _ _ _ _ _ charge
    change res.time≤work+1+(gapPhaseCost L.length+gapTime job)+1+17+1+(reportCost 0+(I.report (I.replace d p L)).length*_)
    omega
  · rw [len]
    let live := t.size+2*L.length
    let n := (I.report J).length
    have hi : z.size≤live := by change z.size≤t.size+2*L.length;omega
    have mid : live≤max peak (live+n) := (Nat.le_add_right ..).trans (le_max_right ..)
    exact runPeak.trans (max_le (max_le (max_le (le_max_left ..) mid) (jp.trans mid))
      (pk.trans ((Nat.add_le_add_right hi n).trans (le_max_right ..))))
  · exact (congrArg (fun n => n+5+(bankIds post.bank).length)
      ((congrArg (fun h : Storage => h.keys.card) heap').trans (congrArg Finset.card keys))).trans size

end DCH.Merger.Physical.PaperReplace
