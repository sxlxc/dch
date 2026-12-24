module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Proposal
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Program
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront
open TieBookWrapper (Heap Row Mem Split)
open MergerBands GuardWindow GuardWindowBridge Schedule Queue
open FingerTree24Mut (Step)
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem Prepared.install_patched {plan : Plan} (a : Prepared plan) {words : Fin 32 → Word}
    (input : Cost.Patchable plan words) :
    ∃ t qs rs, Cost.repairPatched.Runs ((repairArgs plan.start plan.jobs).extend words) t
      (queueWork plan.events.length rs+69*plan.events.length+2+2000)
      (plan.start.size+2*plan.events.length) ∧ Bridged plan qs rs t.heap ∧
      Cost.Meter plan words qs rs ∧ t.extra = words := by
  obtain ⟨ne,fr,g,phy,es,set_,keys,⟨model⟩,slots,divs,wire,proof,back⟩ := input
  let s : Mem := ⟨plan.start.reg,g⟩
  have equal : es.length = plan.events.length := by simpa using congrArg List.length slots
  have sz : plan.frame.keys.card = plan.start.size := by rw [←fr];rfl
  have eq : s.size = plan.start.size := by
    change g.keys.card = _
    rw [keys,sz]
  obtain ⟨u,qs,rs,go,seen⟩ := bridgeQueueCoreRoutine_runs (s:=s) model
  obtain ⟨h,erase,done⟩ := back _ _ _ seen
  have b := wire.matchJobs qs rs done.order done.hits
  obtain ⟨pend,len⟩ := b.pending done (List.Subset.refl _) wire.apart
  have n : qs.length = es.length := by simpa using congrArg List.length done.order
  rw [List.length_zip,← done.hits.length_eq,min_self,n] at len
  have live : Tracks plan.x plan.jumps h := a.tracks.move (fun d i m => done.keep _
    (fun k => wire.free _ (List.mem_append_left _ k) d m)
    (fun k => wire.free _ (List.mem_append_right _ k) d m))
  obtain ⟨tab,rows,off⟩ := wire.indexed
  have keep (i) (m : i ∉ es.map Event.slot ++ dividers es) :=
    done.keep i (fun e => m (List.mem_append_left _ e)) (fun e => m (List.mem_append_right _ e))
  have updated := rows.move (g:=h) (fun v m => ⟨keep _ (off v m).1,keep _ (off v m).2⟩)
  obtain ⟨t,ids,run,lanes,out⟩ := installBypassesCoreRoutine_runs
    (s:=⟨ownerArgs plan.jobs,h⟩) pend live updated wire.unique wire.boxes rfl rfl
  let z := (repairArgs plan.start plan.jobs).extend words
  let guard := Banks.right BridgeWidth 32 4
  have nn : z.reg (Banks.right BridgeWidth 32 1) ≠ z.reg guard := by
    unfold z guard
    rw [show (repairArgs plan.start plan.jobs).extend words =
      Banks.store (repairArgs plan.start plan.jobs).reg words plan.start.heap from rfl,
      Banks.right_reg,Banks.right_reg]
    exact ne
  have pre := Banks.right_runs (a:=(repairArgs plan.start plan.jobs).reg) set_
  have mt := (bridgeQueueCoreRoutine.bank 18).bank_runs words
    (bridgeQueueCoreRoutine.bank_runs (ownerArgs plan.jobs) go)
  have end_ := Banks.right_runs (a:=(u.extend (ownerArgs plan.jobs)).reg) erase
  have last := Routine.bank_runs _ words (Banks.right_runs (a:=u.reg) run)
  rw [← fr] at pre
  have active := Routine.seq_runs guard pre (Routine.seq_runs guard mt
    (Routine.seq_runs guard end_ last))
  have whole := ifEq_false (P:=repairBridges.bank 32) nn active
  refine ⟨_,qs,rs,whole.mono (by rw [equal];omega) ?_,⟨h,ids,⟨es,slots,divs,done⟩,b,lanes,tab,updated,out⟩,
    .inr ⟨g,phy,set_,by rw [seen.order];exact ⟨model⟩,seen.hits,by rw [seen.order];exact proof⟩,?_⟩
  · have w := go.output_size
    have v := erase.output_size
    change h.keys.card ≤ u.size at v
    change max plan.start.size (max plan.start.size (max (s.size+es.length)
      (max u.size (h.keys.card+plan.jobs.length)))) ≤ _
    omega
  · funext i
    exact Banks.right_reg (Banks.store u.reg t.reg t.heap).reg words t.heap i

end DCH.Unified.Merger.PhysMergerFinal.Finish
