module

public import DCH.Merger.Machine.ReplaceSymbolicJournal

import Mathlib.Tactic

/-! Turn the proof retained at return into the three concrete subruns and their shared budget. This specializes the existing bridge selection ledger at zero selection premium. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs
open ReversePatch
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)


namespace Direct.Symbolic
open Filter
open Specialized (Setting)
open Labelled (Manager)
variable {Y : Inputs}
namespace Online.Search
open Tie (Payload)
open BridgeCode (Reg)
variable {s : Setting} {D : Finset Payload}
variable {was : Storage} {t v : BridgeCode.Mem} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {room : Point→Bool→ℕ}
  {dir : ℕ} {addr : Tagged→ℕ} {h : Storage}

structure Eligible (j : Journal) (I Y : Inputs) (p : Point) (d : Bool) : Prop where
  split : ∃pre,I.visible=pre++p::j.end_ ∧ j.C.lo.map Cell.point=pre.getLast?
  high : j.C.hi.map Cell.point=j.end_.head?
  schedule : ∃(view : SpliceView) (seeds : SeedPacket (I.side d).toFinset (I.side (!d)).toFinset view.old),
    view.old=p ∧ view.Valid (I.side d).toFinset (Y.side d).toFinset ∧
      ∀g,savedPairs (j.C.bank g)=seeds.pairs view d g
  link : j.C.link=4
  distinct : (j.tickets.map Ticket.tagged).Nodup
  issued : ∀q∈j.tickets,q.tagged∈requests I Y p
  current : RayScan.Correct Y j.now
  queue : Scheduled j.C I Y p j.start j.tickets
  rays : ∃dir old,PhysicalRays j.C dir old j.now j.start
  stored : ∃dir old,PhysicalRays j.C dir old j.now j.start ∧
    (∀i,RequestData j.C I Y p j.start.heap i old j.now) ∧
    RayScan.Layout j.C I Y dir j.now ∧ Between j.C Y dir j.tickets j.now
  source : ∃dir old,PhysicalRays j.C dir old j.now j.start ∧
    (∀i,RequestData j.C I Y p j.start.heap i old j.now) ∧
    RayScan.Correct I old ∧ j.start.reg 0=.ptr (j.C.loc p)
  layout : RepairBatch.Layout j.C I Y j.tickets
  head_ : j.start.reg 72=nextAt (FiniteQueue.ids j.tickets) .nil

theorem Eligible.price {j : Journal} {loc : Point → ℕ} {chain : Bool → List Cell}
    (data : Eligible j I Y p d) (log : j.Logged I Y p loc chain h)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gone : p∉Y.points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition Y.points)
    (ex : exclusive I) (ex' : exclusive Y) (effect : Y=(J)) : j.paid I Y L.length := by
  obtain ⟨pre,cut,left⟩ := data.split
  obtain ⟨view,seeds,old,valid,pairs⟩ := data.schedule
  subst Y
  subst p
  have bill := replacement_budget ok legal valid gone cut gp gp' ex ex' j.C left data.high
    seeds pairs ∅ ∅ (fun _ _ _ _ mem _ => mem) 0 data.distinct data.issued data.current
    log.served log.sided log.final_
  unfold Journal.paid Journal.native
  simpa only [data.link] using bill

theorem extract (log : SearchLog post v room dir addr h)
    (legal : LegalReplace I d p L) (gone : p∉(J).points) :
    ∃j : Journal,j.Logged I (J) p post.loc post.chain h ∧ Eligible j I (J) p d := by
  obtain ⟨prior,ent,base,old,lost,born,input,ret⟩ := log
  obtain ⟨start,_,_,arg,dispatch⟩ := ret.trace
  obtain ⟨u,y,z,qs,now,dest,run,done_,index,reply⟩ := dispatch.trace
  obtain ⟨h₁,h₂,h₃,fs,rs,job,fin,ray,last,free⟩ := done_.history
  let C := ent.scheduledContext old lost
  let j : Journal := ⟨C,u,qs,now,post.guards.right,fs,rs,job,h₁,h₂,h₃⟩
  refine ⟨j,⟨rfl,rfl,run.prep,fin,ray,last,?_⟩,?_⟩
  · intro q mq f got
    have pub : post.loc q∈activeRows root l r (post.chain false) (post.chain true) post.loc :=
      active_cases.mpr (.inr (.inr (.inr (List.mem_map_of_mem (post.coord_of_point mq)))))
    have preserved := index.frame (post.loc q) 5
      (.inl (fun a m eq => ent.private_ a (post.coord_of_vertex m) false (eq ▸ pub)))
    rw [reply.exact_,post.edit_frame legal gone _ _ 5 (.inr (by decide)),preserved,free] at got
    rw [FingerTree.Code.read,eraseAll_lookup] at got
    split at got
    · contradiction
    · exact got
  · have left : C.lo.map Cell.point=post.guards.left.getLast? := by
      change (post.guards.left.getLast?.map ent.oldCell).map Cell.point=_
      cases post.guards.left.getLast? <;> rfl
    have right : C.hi.map Cell.point=post.guards.right.head? := by
      change (post.guards.right.head?.map ent.oldCell).map Cell.point=_
      cases post.guards.right.head? <;> rfl
    exact ⟨⟨_,post.guards.publicCut,left⟩,right,⟨post.view,post.seeds,post.old,post.valid,post.pairs⟩,
      rfl,run.queue.tags,run.queue.issued,run.current,run.queue,⟨_,_,run.rays⟩,
      ⟨_,_,run.rays,run.requests_,run.rayLayout,run.between⟩,
      ⟨dir,old,run.rays,run.requests_,arg.archive.correct,(run.ports _ (by decide)).trans post.retiring.1⟩,
      run.layout,run.head_⟩

end Online.Search

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
