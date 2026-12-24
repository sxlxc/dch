module

public import DCH.Merger.Machine.ScanPivotDynamicSupply
import Mathlib.Tactic

/-! Two creation sweeps initialize the actual forward and reverse archive. Their total charge includes all saved progress, carries, borrowed blocks and the root exchange. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Ordinary
open Exchange Seeding EqualityIndex.Pivot.Shared.Incremental

variable {I : Inputs} {d : Bool} {b : Builder I d}
  {z : Model I (!d) (I.side d).toFinset} {g : List Descriptor} {n v : ℕ}

theorem first (exec : b.Runs) (ok : b.Checked) :
    ∃f m u,Supplied b.model f m u := by
  obtain ⟨n,queue,charge⟩ := boot_queue exec.geometric.first.traces
  rw [←b.arc.view.retained] at queue
  have count : 1+(I.side (!d)).length+(I.side d).length=1+I.left.length+I.right.length := by
    cases d
    · change 1+I.right.length+I.left.length=_
      omega
    · rfl
  have budget := ok.initial.correct.first.cost
  rw [count] at budget
  unfold Seeding.Directional.work at budget
  exact supply ok.valid queue (by omega)

theorem second (exec : b.Runs) (ok : b.Checked) :
    ∃z g n v,Model.Turn I d b.model z 16 ∧ Supplied z g n v ∧ Back b.model g v := by
  obtain ⟨l,r,m,u,sw⟩ := ok.valid.ready.turn
  let a : Direct.Archive b.model.other b.model.table b.model.K b.model.G := ⟨l,r,m,u⟩
  let z : Model I (!d) (I.side d).toFinset :=
    ⟨b.model.source,b.model.other,b.model.table,b.model.K,b.model.G,a,b.model.fixed,b.model.moving,
     b.model.links,b.model.pins.exchange,b.model.markers,b.model.cache.turn⟩
  have run : Model.Turn I d b.model z 16 := .roots b.model a sw
  have valid := (run.correct ok.valid).1
  have call := exec.geometric.second.traces
  obtain ⟨n,queue,charge⟩ := boot_queue call
  have slots : inside z.arc.main=Seeding.records b.arc.plan.right.pieces := by
    change inside m=_
    rw [sw.forward]
    change (outside b.arc.view.back).map Exchange.Record.active=_
    rw [b.arc.view.held,call.original]
  rw [←slots] at queue
  have count : 1+(I.side d).length+(I.side (!d)).length=1+I.left.length+I.right.length := by
    cases d
    · rfl
    · change 1+I.right.length+I.left.length=_
      omega
  have budget := ok.initial.correct.second.cost
  rw [count] at budget
  unfold Seeding.Directional.work at budget
  obtain ⟨g,t,v,done⟩ := supply valid queue (by omega)
  have back : Installed b.model.source.heap b.model.loc b.model.other (inside m) g v := done.front
  rw [sw.forward] at back
  exact ⟨_,_,_,_,run,done,back.inverse⟩

structure Created (b : Builder I d) (f g : List Descriptor) (cost u v : ℕ) : Prop where
  run : b.Runs
  checked : b.Checked
  reported : b.res.output=I.visible.map b.model.loc
  supply : ∃z m n,Model.Turn I d b.model z 16 ∧ Supplied b.model f m u ∧
    Supplied z g n v ∧ cost=b.time+m+n+16
  front : Front b.model f u
  back : Back b.model g v
  costed : cost+u+v≤(assembleRate+8080416)*(1+I.left.length+I.right.length)
  space : b.model.size+(f.map cells).sum+(g.map cells).sum≤8000*(1+I.left.length+I.right.length)

theorem build (exec : b.Runs) (ok : b.Checked) : ∃f g cost u v,Created b f g cost u v := by
  obtain ⟨f,m,u,init⟩ := first exec ok
  obtain ⟨z,g,n,v,swap,other,back⟩ := second exec ok
  refine ⟨f,g,b.time+m+n+16,u,v,exec,ok,ok.source.source.handles,
    ⟨_,_,_,swap,init,other,rfl⟩,init.front,back,?_,(space ok.valid init.front back).2.2⟩
  have := ok.cost
  have := init.cost
  have := other.cost
  rw [Nat.add_mul assembleRate]
  omega

variable (d) in
theorem create (legal : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    (crossed : Crossed (I.side (!d)).toFinset (I.side d).toFinset) :
    ∃b : Builder I d,∃f g cost u v,Created b f g cost u v := by
  obtain ⟨b,exec,ok⟩ := Builder.build d legal gp ex crossed
  exact ⟨_,build exec ok⟩

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
