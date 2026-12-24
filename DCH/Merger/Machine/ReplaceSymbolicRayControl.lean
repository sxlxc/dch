module

public import DCH.Merger.Machine.ReplaceSymbolicControls
import Mathlib.Tactic

/-! The two saved ray directories decide which of the four endpoint events to test. A changed ray reads one opposite endpoint and compares its column to the public guards. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Online.Search
open PointerMachine FingerTree.Code SourceSplice BridgeCode Overlay
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference
open BridgeCode.RequestHeap (World)
open FiniteQueue (Ticket)
open scoped Classical

variable {I Y : Inputs} {p : Point} {W : World} {C : RepairBatch.Context} {e : ExecutedSearch}
  {a : Args} {v : BridgeCode.Mem} {h k t : Storage}

namespace Native

private theorem same_point {x y : Cell} (a : HasPayload h x) (b : HasPayload h y)
    (eq : x.addr=y.addr) : x.point=y.point := by
  obtain ⟨left,r,lr,xr,yr⟩ := a
  obtain ⟨right,s,ls,xs,ys⟩ := b
  rw [eq,right] at left
  have base : x.base=y.base := (Word.ptr.inj (Option.some.inj left)).symm
  rw [base,ls] at lr
  obtain rfl := Option.some.inj lr
  exact Prod.ext (Word.scalar.inj (xr.symm.trans xs)) (Word.scalar.inj (yr.symm.trans ys))

private theorem owner {q : Point} (prepared : RepairBatch.Prepared C I Y p v)
    (visible : p∈I.visible) (mq : q∈I.visible) (eq : C.loc q=C.loc p) : q=p := by
  obtain ⟨vx,lx,px⟩ := prepared.public_ _ mq
  obtain ⟨vy,ly,py⟩ := prepared.public_ _ visible
  exact vx.symm.trans ((same_point px py (lx.trans (eq.trans ly.symm))).trans vy)

variable {dir : ℕ} {old now : Ray→Option RayRow}

theorem ray_decision {i : Ray} {job : Option ExecutedSearch}
    (ready_ : C.toWorld.Ready v) (prepared : RepairBatch.Prepared C I Y p v)
    (ok : I.Legal) (legal : Y.Legal) (visible : p∈I.visible)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition Y.points)
    (ex : exclusive I) (ex' : exclusive Y)
    (phys : PhysicalRays C dir old now v) (earlier : RayScan.Correct I old)
    (current : RayScan.Correct Y now) (pivot : v.reg 0=.ptr (C.loc p))
    (req : RequestData C I Y p v.heap i old now) (result : RayScan.Result C I Y p i now h k job) :
    Tested v (rayGate i) job.isSome := by
  obtain ⟨u,call,heap,_,flag,hold⟩ := request_exec v I Y p i ok gp ex legal gp' ex'
    dir C.loc old now earlier current phys.table phys.regs phys.port ready_.nul pivot
    (fun _ mq => owner prepared visible mq) req.retained req.fresh_ req.linked
  change u.reg 18=rowWord (scheduledRow I Y p i now) at flag
  have nul := (hold 5 (by decide)).trans ready_.nul
  cases sel : scheduledRow I Y p i now with
  | none =>
    rw [RayScan.Result,sel] at result
    have no : u.reg 18=.nil := by rw [flag,sel];rfl
    have halt : (Comparison.equal 18 5).target u=some true := by simp [Comparison.target,nul,no]
    exact ⟨u,by simp only [rayGate,Script.exec,call,Option.bind_some,halt,ite_true],by simp [no,result.2]⟩
  | some row =>
    rw [RayScan.Result,sel] at result
    obtain ⟨x,y,tip,end_,_,tag,active,_⟩ := result
    have yes : u.reg 18=.ptr row.addr := by rw [flag,sel];rfl
    have go : (Comparison.equal 18 5).target u=some false := by simp [Comparison.target,nul,yes]
    have hd := (hold (header (!i.1)) (by cases i.1 <;> decide)).trans (ready_.headers _)
    have read_ := endpoint_read (ready_.threads (!i.1)) i.2
    rw [end_] at read_
    let b := u.put 36 (.ptr tip.addr)
    have move : (BridgeCode.load (header (!i.1)) (endField i.2) 36 : Code).exec u=some b :=
      read_exec hd (heap ▸ read_)
    have tm : tip∈C.xs (!i.1) := by
      cases eq : i.2 <;> rw [eq] at end_
      · exact List.mem_of_mem_getLast? end_
      · exact List.mem_of_mem_head? end_
    have data : HasPayload b.heap tip := heap ▸ Chain.hasPayload (ready_.threads _).cells tm
    obtain ⟨z,test,_,accepted,_⟩ := guards_exec i.2 b x y tip C.lo C.hi rfl data
      ((hold 1 (by decide)).trans ready_.gl) ((hold 3 (by decide)).trans ready_.gh) nul
      (heap ▸ ready_.lv) (heap ▸ ready_.hv)
    have pointer : b.reg 18=.ptr row.addr := yes
    refine ⟨z,by simp only [rayGate,Script.exec,call,Option.bind_some,go,Bool.false_eq_true,ite_false,move,test],?_⟩
    rw [accepted,tag,pointer,active]
    split <;> rename_i h <;> simp [h]

private theorem ray_price (i : Ray) (is : List Ray) (b : Bool) (f : Fin 9) :
    charge ⟨.nil,i::is,true⟩ (rayCode i) b 0 ≤ serviceToll i f := by
  change (rayGate i).cost+1+0+(if b then (rayCode i).cost else 0)≤_
  simp only [rayGate,rayCode,Script.cost,BridgeCode.load,serviceToll,RayScan.searchOverhead]
  split <;> omega

theorem Decisions.append_rays {is : List Ray} {rs : List (Option ExecutedSearch)}
    (ready_ : C.toWorld.Ready v) (prepared : RepairBatch.Prepared C I Y p v)
    (ok : I.Legal) (legal : Y.Legal) (visible : p∈I.visible)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition Y.points)
    (ex : exclusive I) (ex' : exclusive Y)
    (phys : PhysicalRays C dir old now v) (earlier : RayScan.Correct I old)
    (current : RayScan.Correct Y now) (pivot : v.reg 0=.ptr (C.loc p))
    (req : ∀i,RequestData C I Y p v.heap i old now)
    (history : Results C I Y p now h k is rs)
    {bs : List Bool} {n : ℕ} (last : Decisions v ⟨.nil,[],true⟩ bs n) :
    ∃j,Decisions v ⟨.nil,is,true⟩ (rs.map Option.isSome++bs) j ∧ j≤passToll C.link is+n := by
  induction history with
  | nil => exact ⟨_,last,by simp [passToll]⟩
  | @cons h k t i job is rs result _ ih =>
    obtain ⟨l,tail,price⟩ := ih
    have test := ray_decision ready_ prepared ok legal visible gp gp' ex ex' phys earlier
      current pivot (req _) result
    refine ⟨_,.step .ray test tail,?_⟩
    have head := ray_price i is job.isSome C.link
    rw [passToll]
    omega

end Native

end DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Online.Search
