module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.BeforePublication
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecMeasured
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RepackBefore
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open GuardWindow.Queue (Ticket)
open SpineCore.Init
open MergerCharges
open TieBookWrapper (Mem)
set_option maxRecDepth 4096


namespace Before

variable {P : Invariant} {d : Directory} {root : ℕ} {I J : Inputs} {K G : Finset Point}
  {side flip : Bool} {q : Point} {L : List Point} {u u' : Name} {p : Plan}
  {k front phase : ℕ} {h f : Heap} {w : SpineBack.Window} {s out : Start.Memory}
  {job : Start.Work root I J K G u side flip q L h f s out}
variable (a : Publication P d k front phase job u' p w)

structure Pending (P : Invariant) (d : Directory)
    (job : Start.Work root I J K G u side flip q L h f s out)
    (w : SpineBack.Window) (u' : Name) (k' n : ℕ) (h' : Heap) : Prop where
  facts : ∃ x full masks, Fuse.Ready J G u' root x full ∧
    spine x = w.sites.full ∧ Fuse.ScheduleOK J G job.x x w.sites.mid ∧
    Packed masks full h' ∧ Codec.Repack.sound x masks ∧ MaskData job x masks ∧
    Guarded x J G ∧ (FirmTrees job.x → FirmTrees x) ∧
    (∀ v ∈ x.all, ∀ i ∈ v.base, v.point.pt ∈ J.points ∧ i = d.base v.point.pt) ∧
    (∀ᶠ τ in levels, n ≤ Selective.Visible.charge x w (painted τ J G) τ) ∧
    Fuse.energy x ≤ Fuse.energy job.x + L.length ∧
    k' = P.pricing.balance J G x + price*w.sites.mid.length + Selective.work w

namespace Publication

def input (p : Plan) (w : SpineBack.Window) (recorded : ArchivePath.State)
    (regs : Fin R_core → Word) : Store R_spine_back 10 :=
  Banks.store (p.input regs).reg (Selective.fromSaved w recorded) p.start.heap

include a

set_option maxHeartbeats 850000 in
theorem back (edit : PerturbedEdit I K side q L J G flip)
    (regs : Fin R_core → Word)
    (commit : Repair.PreparedCommit a.run.log a.run.book flip p.hull.pre regs a.run.t.heap a.committed)
    (accept : a.setup.accepts (regs ∘ Repair.serviceSlot)) :
    ∃ t k' h' workBack n, (Repair.spine flip a.setup.code).Runs (input p w a.recorded regs) t (workBack+n+Repair.totalOverhead + 7*(delivered I J q).length)
      (p.size+(delivered I J q).length) ∧
      t.reg ⟨9,by have := SpineBack.room;omega⟩ = .ptr root ∧ Pending P d job w u' k' n h' ∧
      Output flip d I J G q u' t.heap h' f (t.reg ⟨0,by have := SpineBack.room;omega⟩) ∧
      (∀ z ∈ I.visible, z ≠ q → u' z = u z) ∧
      front+phase+prep p+workBack+k' ≤ k+(C_back+P.pricing.rate)*units I J L := by
  obtain ⟨t,run,rootAt,words,out⟩ := a.runCore edit regs commit
  obtain ⟨report,sep⟩ := returned (t:=t) edit out
  obtain ⟨b,part,finish⟩ := frameReturn report
  have accept' : a.setup.accepts (t.reg ∘ Repair.access) := words.symm ▸ accept
  obtain ⟨v,call,part',low,top⟩ := Repair.service_runs (s:=t) (a.setup.action _ accept') rfl part
  have before_ := (Routine.seq_runs zero run call).mono le_rfl (max_le le_rfl run.output_size)
  obtain ⟨n,z,j,full,last,sp,ov,header,packed,geo⟩ :=
    Codec.measured_refresh a.live a.logic (outer:=a.placed) a.setup part' a.start a.local_
  have ready := Fuse.Ready.make a.live ov header a.logic (geo.mono fun _ g => g.1)
    a.tags a.tips a.free a.empty a.clean
  have composed := (Banks.runs 8 before_ last).mono
    (show _ ≤ p.work a.run.rs (delivered I J q).length+1+n+Repair.totalOverhead+7*(delivered I J q).length by unfold Repair.totalOverhead; omega)
    (max_le le_rfl before_.output_size)
  rw [input,Selective.savedArgs a.hand]
  have output := finish _ _ sp
  have ret := (Banks.left_reg v.reg z.reg z.heap zero).trans low
  rw [←ret] at output
  refine ⟨_,_,j,_,n,composed,(Banks.left_reg v.reg z.reg z.heap rootPort).trans (top.trans rootAt),
    ?_,output,(a.repair.names.order edit).2,a.paid⟩
  exact ⟨a.y,full,a.setup.masks,ready,a.order,a.schedule ready,packed,
    fun i m => Codec.deep_of_interior (Codec.interior a.setup.locs a.setup.shelter i m),
    a.pack,a.guard,a.solid,a.repair.base,geo.mono fun _ g => g.2,a.energy,rfl⟩

end Publication
end Before

end DCH.Unified.Merger.PhysMergerFinal.Finish
