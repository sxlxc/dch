module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecSelective
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Publication
public import DCH.Unified.Merger.PhysMergerFinal.Selective.Density
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ServiceRun
import Mathlib.Tactic

/-! Reconstruct the live graph from the single joined heap, and attach
the historical evidence to that specific interpretation. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical

open GuardWindow.Queue (Ticket)
open SpineCore.Init
open MergerCharges
open TieBookWrapper (Mem)
set_option maxRecDepth 4096

variable {P : Invariant} {d : Directory} {root : ℕ} {I J : Inputs} {K G : Finset Point}
  {side flip : Bool} {q : Point} {L : List Point} {u u' : Name} {p : Plan}
  {k front phase : ℕ} {h f : Heap} {w : SpineBack.Window} {s out : Start.Memory}
  {job : Start.Work root I J K G u side flip q L h f s out}
variable (a : Publication P d k front phase job u' p w)

namespace Publication
include a

theorem runCore (edit : PerturbedEdit I K side q L J G flip) (regs : Fin R_core → Word)
    (commit : Repair.PreparedCommit a.run.log a.run.book flip p.hull.pre regs a.run.t.heap a.committed) :
    ∃ t, (Repair.body flip).Runs (p.input regs) t
      (p.work a.run.rs (delivered I J q).length + Repair.overhead + 7*(delivered I J q).length) (p.size+(delivered I J q).length) ∧
      t.reg rootPort = .ptr root ∧ t.reg ∘ Repair.access = regs ∘ Repair.serviceSlot ∧ Delivery flip (values d J G u') (delivered I J q)
        t.heap (p.hull.heap (values d J G u') (delivered I J q) a.core) f (t.reg zero) := by
  obtain ⟨t,go,dir,words,out⟩ := Repair.body_runs a.run.runs commit (a.readyAt edit)
  exact ⟨t,go,dir.trans (congrArg Word.ptr a.rootAt),words,out⟩

omit a in
private def includeSelective {I J L x y front phase n scale}
    (a : SpineFees I J L x y front phase n scale) {w : SpineBack.Window}
    (count : w.sites.mid.length ≤ n)
    (cost : Selective.work w+1 ≤ localRate scale * (units I J L + w.sites.mid.length)) :
    Fees I J L x y front (phase+(Selective.work w+1)) n :=
  { a.toFees with
    prior := a.prior + localRate scale * (1+a.locality)
    priorPer := a.priorPer + localRate scale * a.multiplicity
    other := SpineBack.account a.other (count.trans a.cover) cost
    packet := a.fixed
    room := a.variableCost }

theorem restore (past : TipHistory job.x I K)
    (edit : PerturbedEdit I K side q L J G flip)
    (dir : DirStored10 d f (I.points ∪ L.toFinset))
    (sep : (p.hull.heap (values d J G u') (delivered I J q) a.core).Disjoint f) :
    ∃ base, LiveGraph a.y root base a.placed a.tab ∧ Logical a.y J G u' ∧ Bases d J a.y a.placed ∧
      TipHistory a.y J G ∧
      Incoming a.y a.tab w J G root a.placed a.setup.target ∧
      (∀ z ∈ I.visible, z ≠ q → u' z = u z) ∧
      front+phase+prep p+(p.work a.run.rs (delivered I J q).length+1+Selective.work w)+P.pricing.balance J G a.y ≤
        k+(C_back+P.pricing.rate)*units I J L := by
  have graph := a.repair.graph
  rw [a.rootAt] at graph
  have live : LiveGraph a.y root a.base a.placed a.tab :=
    ⟨graph,a.placement,a.slots,a.index,a.hits⟩
  have stable := (a.repair.names.order edit).2
  have logic := a.repair.logical_of_renewal a.run.joined edit (before job).logical.cert
    (a.renewal.imp_left And.left) a.hits a.full
  have valid : ∀ v ∈ a.y.all, wellFormedTag v.point := by
    obtain ⟨_,_,pool,_⟩ := a.repair.index.geometry.exists
    exact fun v mv => wellFormedTag_of_mem_activePool (pool v mv)
  have hist : TipHistory a.y J G := by
    rcases a.renewal with old | new_
    · exact recover_tips (job:=job) past edit logic valid a.run.joined old.1
    exact ⟨new_.history⟩
  have entry := a.setup.incoming.normalized
  have ds := nextDir edit dir
  refine ⟨_,live,logic,⟨?_,ds.2,a.repair.base⟩,hist,a.setup.incoming,stable,?_⟩
  · intro z mz n
    obtain ⟨_,lk,_⟩ := ds.1 z mz
    rw [←entry.keys,Window.clean,Wipe.keys,a.setup.frame.keys] at n
    exact sep _ (Finmap.mem_keys.mp n) (Finmap.mem_of_lookup_eq_some lk)
  rcases a.fees with ⟨baseRate,time,_,fee,⟨fees⟩⟩ | other
  case inr => exact other.2
  rw [baseRate]
  change _ + charge J a.y ≤ k + C_back * units I J L
  have bill := paid edit a.run.joined (schedule_bound edit a.events)
    (includeSelective fees (chargeSites live entry.order a.stored)
      time)
  omega

def input (p : Plan) (w : SpineBack.Window)
    (job : Start.Work root I J K G u side flip q L h f s out)
    (regs : Fin R_core → Word) : Store R_spine_back 10 :=
  Banks.store (p.input regs).reg (Selective.fromSaved w (saved job)) p.start.heap

set_option maxHeartbeats 850000 in
theorem back (past : TipHistory job.x I K)
    (edit : PerturbedEdit I K side q L J G flip)
    (dir : DirStored10 d f (I.points ∪ L.toFinset)) (regs : Fin R_core → Word)
    (commit : Repair.PreparedCommit a.run.log a.run.book flip p.hull.pre regs a.run.t.heap a.committed)
    (accept : a.setup.accepts (regs ∘ Repair.serviceSlot)) :
    ∃ t k' h' workBack, (Repair.spine flip a.setup.code).Runs (input p w job regs) t (workBack+Repair.totalOverhead + 7*(delivered I J q).length)
      (p.size+(delivered I J q).length) ∧
      t.reg ⟨9,by have := SpineBack.room;omega⟩ = .ptr root ∧ Codec.Pending P d root J G u' k' h' a.y a.setup.masks ∧
      Output flip d I J G q u' t.heap h' f (t.reg ⟨0,by have := SpineBack.room;omega⟩) ∧
      (∀ z ∈ I.visible, z ≠ q → u' z = u z) ∧
      front+phase+prep p+workBack+k' ≤ k+(C_back+P.pricing.rate)*units I J L := by
  obtain ⟨t,run,rootAt,words,out⟩ := a.runCore edit regs commit
  obtain ⟨report,sep⟩ := returned (t:=t) edit out
  obtain ⟨base,live,logic,ds,hist,entry,stable,bill⟩ := a.restore past edit dir sep
  obtain ⟨b,part,finish⟩ := frameReturn report
  have accept' : a.setup.accepts (t.reg ∘ Repair.access) := words.symm ▸ accept
  obtain ⟨v,call,part',low,top⟩ := Repair.service_runs (s:=t) (a.setup.action _ accept') rfl part
  have before_ := (Routine.seq_runs zero run call).mono le_rfl (max_le le_rfl run.output_size)
  obtain ⟨z,j,full,last,sp,ov,header,packed⟩ := Codec.projected_refresh live logic (outer:=a.placed) a.setup part' a.start a.local_
    (Selective.bounded live.graph logic entry.normalized.order)
  have composed := (Banks.runs 8 before_ last).mono
    (show _ ≤ p.work a.run.rs (delivered I J q).length+1+Selective.work w+Repair.totalOverhead+7*(delivered I J q).length by unfold Repair.totalOverhead; omega)
    (max_le le_rfl before_.output_size)
  rw [input,Selective.savedArgs a.hand]
  have output := finish _ _ sp
  have ret := (Banks.left_reg v.reg z.reg z.heap zero).trans low
  rw [←ret] at output
  exact ⟨_,P.pricing.balance J G a.y,j,_,composed,(Banks.left_reg v.reg z.reg z.heap rootPort).trans (top.trans rootAt),
    ⟨full,⟨⟨base,a.tab,a.placed,live,logic,ds,rfl,ov,header⟩,hist,a.extra,rfl⟩,
      packed,Codec.interior a.setup.locs a.setup.shelter⟩,output,stable,bill⟩

end Publication

end DCH.Unified.Merger.PhysMergerFinal.Finish
