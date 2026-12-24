module

public import DCH.Merger.Machine.ReplaceSpineCall
public import DCH.Merger.SearchSpineProject

/-! Erase the new list instructions while preserving the memory, output and time of the original dual pass. -/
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

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
variable {x : Opened s u p L} {r : RepairTrace x} {csp handle : ℕ}
variable {edge : Fields} {tags : Point → EdgeNames}
variable {store : CutStore} {fixed : Point → EdgeNames} {sweep : Sweep} {N : Finset Shortcut}
variable {a : IndexedArchive u.table x.next N} {updated : CutStore} {g h : ReversePatch.Links.Store}


theorem RepairTrace.UpdateThreads.passes {time : ℕ} (run : r.UpdateThreads lo hi g h time) :
    ∃(k : Mem) (array : ColumnArray (UpperChain (discretize T u.G))) (tail : CallResult (StreamState d)),
      StartRead x.post u.whole u.nameAt r.clip u.search k r.slice.i r.slice.j array ∧
      dualRun u.book u.ids k lo hi u.sta r.clip.renew.out.tape u.base u.valid r.slice.part.live array
        u.K x.next u.aux (x.post.valid.packetArray x.back) x.post.view u.rev.blocks (u.aux.guard u.faces)
        r.built x.t x.v d tail
        (Emission r.slice.edit d u.selected u.owners u.faces r.proposals) ∧
      r.res=chargePass x.v.size
        (beginWork (r.clip.clip.cursor.collect r.slice.i.point.1 r.slice.j.point.1) L.length r.clip.work) tail := by
  obtain ⟨k,arr,ll,rr,seeds,input,bs,src,forward,reverse,out,work,outer,start,_,_,access,guards,one,update,emit,rim,packet,res,_⟩ := run
  rw [access.2.2] at guards res
  exact ⟨k,arr,_,start,⟨input,bs,src,forward,reverse,out,outer,guards,one,update.erase,emit,rim,packet,rfl⟩,res⟩

end DCH.Merger.Physical.PaperReplace
