module

public import DCH.Merger.Machine.ReplaceQuietPairs

/-! The same bridge representation before and after the marked edit.
This closes the inductive part of the return proof for both sources,
with no precondition on a future replacement. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

variable {s u y z : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old now : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room} {qs : List Ticket}
  {arg : ent.DispatchInput s dir addr old lost born} {run : arg.Result u qs now}
  {done_ : run.Drained y} {dest : Tagged→ℕ} {published : done_.Reindexed z dest}
local notation "ctx_" => ent.scheduledContext old lost
local notation "drop_" => discarded post prior (Context.retiredIds ctx_)
local notation "active" => activeRows root l r (post.chain false) (post.chain true) post.loc
variable {h : Storage}
  {returned : published.Returned h}
local notation "curr" => (fun g => post.chain g)

variable {atlas : Atlas I (fun g => cells g A B)}
local notation "before_" => BridgeImage was I root l r A B es prior dir addr old atlas
local notation "newSrc" => (fun g => cells g (post.chain false) (post.chain true))

def SplicePost.Renewed (post : SplicePost was t I d p L root l r A B es xs slots)
    (h : Storage) (room : Point→Bool→ℕ) (dir : ℕ) (addr : Tagged→ℕ) :=
  ∃(es' : List Item) (dest : Tagged→ℕ) (now : Ray→Option RayRow)
    (next : Atlas (J) (fun g => cells g (post.chain false) (post.chain true))),
    BridgeImage h (J) root l r (post.chain false) (post.chain true) es' room dir dest now next ∧
    (∀q∈(J).points,locate es' q=post.loc q) ∧
    (∀a∈I.eventSet,a∈(J).eventSet → dest a=addr a)

theorem BridgeEntry.DispatchInput.Result.Drained.Reindexed.Returned.renew_at (ret : published.Returned h)
    (rep : before_) (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (layout : RetirementLayout post prior room)
    (prior_ : arg.PriorFields) (marks : CutMarks was v.heap A B p (atlas.data p) prior room) :
    ∃(es' : List Item) (next : Atlas (J) newSrc),
      BridgeImage h (J) root l r (post.chain false) (post.chain true) es' room dir dest now next ∧
      (∀q∈(J).points,locate es' q=post.loc q) := by
  obtain ⟨_,tab⟩ := rep.ready
  obtain ⟨regs,idx⟩ := ret.indexed
  obtain ⟨es',table,agree⟩ := idx.table
  have before := run.start_arcs rep legal gone ex ex' prior_ marks
  have stay := run.quiet rep legal gone gp gp' ex ex' prior_ marks
  obtain ⟨next,arcs⟩ := ret.arcs rep legal gone gp' ex' layout before stay table agree
  have events := ret.archive tab.legal legal gone gp gp' ex ex' layout prior_ table agree
  have names (q) (mq : q∈(J).points) := agree q (post.coord_of_point mq)
  have loc (q) (mq : q∈(J).visible) := names q (upperVertices_subset _ (mem_upperChain.mp mq))
  refine ⟨es',next,⟨⟨regs,table⟩,arcs,?_,ent.unique,events,incoming_congr ret.entry.bridges loc,?_,?_⟩,names⟩
  · intro q mq g hit
    exact ent.private_ q mq g (footprint_in_active table agree hit)
  · intro q mq no
    rw [names q mq]
    exact ret.hidden q mq no
  · rw [List.map_congr_left loc]
    exact ret.entry.neighbors

theorem BridgeEntry.DispatchInput.Result.Drained.Reindexed.Returned.renew (ret : published.Returned h)
    (rep : before_) (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (layout : RetirementLayout post prior room)
    (prior_ : arg.PriorFields) (marks : CutMarks was v.heap A B p (atlas.data p) prior room) :
    post.Renewed h room dir addr := by
  obtain ⟨es',next,image,names⟩ := ret.renew_at rep legal gone gp gp' ex ex' layout prior_ marks
  exact ⟨es',dest,now,next,image,names,published.next.common⟩

variable {input : ent.MarkedDelta s dir addr old lost born}

theorem BridgeEntry.MarkedDelta.Returned.renew (ret : input.Returned h)
    (rep : before_) (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (packet : PublicBases I xs dir addr)
    (marks : CutMarks was v.heap A B p (atlas.data p) prior room) : post.Renewed h room dir addr := by
  obtain ⟨_,table⟩ := rep.ready
  have layout := ent.retirement_facts table legal gone atlas rep.arcs rep.private_ rep.unique
  have protect := ent.protected_events table legal gp ex rep.events packet
  obtain ⟨_,_,reads,arg,after_⟩ := ret.trace
  have prior_ := input.before protect rep.events arg reads
  obtain ⟨_,_,_,_,_,_,_,_,_,returned⟩ := after_.trace
  exact returned.renew rep legal gone gp gp' ex ex' layout prior_ marks

end DCH.Merger.Physical.PaperReplace
