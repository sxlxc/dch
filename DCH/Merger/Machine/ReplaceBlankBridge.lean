module

public import DCH.Merger.Machine.ReplaceBlankFeed
public import DCH.Merger.Machine.ReplaceSearchLog

/-! With no finite changes the bridge machinery still processes incident bridges and rays. The same machine execution returns the locator list, new event directory and frame for all untouched rows. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

variable {dir : ℕ} {addr : Tagged→ℕ} {old : Ray→Option RayRow} {ent : BridgeEntry post prior v room}
  {atlas : Atlas I (fun g => cells g A B)} {handle : ℕ} {reuse : Point → Option ℕ} {csp : ℕ}
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)
local notation "before_" => BridgeImage was I root l r A B es prior dir addr old atlas

def blankProgram (d : Bool) := appendRepairs d (blankFeed d)
abbrev BlankState (d : Bool) := (wideInterface (blankProgram d)).machine.State

def blankExec (was : Storage) (d : Bool) (handle : ℕ) (L : List Point) (reuse : Point → Option ℕ)
    (out : CallResult (BlankState d)) :=
  (wideInterface (blankProgram d)).evaluates
    ((blankProgram d).state (blankProgram d).first (blankStart was d handle L reuse)) out

structure Preserved (post : SplicePost was t I d p L root l r A B es xs slots)
    (v : Mem) (room : Point→Bool→ℕ) (dir : ℕ) (addr : Tagged→ℕ) (pub : Point→EndRow)
    (h : Storage) (es' : List Item) (dest : Tagged→ℕ) : Prop where
  renewed : ∃(now : Ray→Option RayRow) (next : Atlas (J) (fun g => cells g (post.chain false) (post.chain true))),
    BridgeImage h (J) root l r (post.chain false) (post.chain true) es' room dir dest now next
  names : ∀q∈(J).points,locate es' q=post.loc q
  common : ∀a∈I.eventSet,a∈(J).eventSet → dest a=addr a
  frame : SharedFrame post v.heap h room dir addr dest [] pub
  log : SearchLog post v room dir addr h

variable {pub : Point→EndRow}

theorem BridgeEntry.blank_bridge (ent : BridgeEntry post prior v room)
    (run : SourceRun was d handle L reuse t v) (rep : before_) (legal : LegalReplace I d p L)
    (gone : p∉(J).points) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (packet : PublicBases I xs dir addr)
    (marks : CutMarks was v.heap A B p (atlas.data p) prior room)
    (equal : finiteTags (J)=finiteTags I) (located : ∀z∈finiteTags I,(pub z.point).addr=addr z)
    (sel : Finset Point) (csp : ℕ) :
    ∃(res : CallResult (BlankState d)) (es' : List Item) (dest : Tagged→ℕ),
      blankExec was d handle L reuse res ∧ Preserved post v room dir addr pub res.state.heap es' dest ∧
      res.output=(I.report (J)).map post.loc ∧
      res.time+repairPotential (J) sel csp≤blankWork d L.length+repairPotential I sel csp+
        repairConstant csp*(1+L.length+res.output.length) ∧
      res.peak≤max (openPeak was L.length) (v.size+4+res.output.length) ∧
      res.state.heap.keys.card+I.eventSet.card+5+(bankIds post.bank).length=v.size+(J).eventSet.card := by
  have input := ent.blank_delta equal dir addr old
  have bounds : ent.Boundaries (emptyQueues t v) dir addr pub :=
    ⟨input.frame,fun _ => rfl,located,by simp [equal]⟩
  have committed : Committed I (J) d (emptyQueues t v) (emptyQueues t v) ∅ 0 [] pub [] [] :=
    ⟨input.delta,trivial,by simp,rfl,⟨fun _ _ _ _ _ _ => rfl,by simp,fun _ => id,fun _ _ _ => rfl⟩,fun _ _ => rfl⟩
  obtain ⟨res,exec,output,ret,_,cost,height⟩ := input.evaluation rep legal gone gp gp' ex ex' packet
    (fun _ => rfl) sel sel (fun _ _ _ _ inSel _ => inSel) csp t.reg (fun _ => .nil) _ _ run.blank_feed
  obtain ⟨es',dest,now,next,img,names,common,frame⟩ :=
    ret.shared rep legal gone gp gp' ex ex' packet marks bounds committed
  obtain ⟨_,table⟩ := rep.ready
  exact ⟨res,es',dest,exec,⟨⟨now,next,img⟩,names,common,frame,⟨prior,ent,_,old,[],[],input,ret⟩⟩,output,cost,height,
    ret.balance table.legal legal gp gp' ex ex'⟩

end DCH.Merger.Physical.PaperReplace
