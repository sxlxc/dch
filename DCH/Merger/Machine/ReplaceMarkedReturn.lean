module

public import DCH.Merger.Machine.ReplaceSpaceExact
public import DCH.Merger.Machine.ReplaceSeparatedPublic

/-! The public result of the marked replacement. One execution
pays for all bridge work and returns a readable locator table, both
source threads, all current event and contact records, and the exact
retained-space change on its actual return heap. -/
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

variable {s : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room} {atlas : Atlas I (fun g => cells g A B)}
local notation "before_" => BridgeImage was I root l r A B es prior dir addr old atlas

theorem BridgeEntry.MarkedDelta.return_call (input : ent.MarkedDelta s dir addr old lost born)
    (rep : before_) (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (packet : PublicBases I xs dir addr)
    (marks : CutMarks was v.heap A B p (atlas.data p) prior room)
    (fingers : ∀i,read s.heap dir (rayField i)=read v.heap dir (rayField i))
    (sel next : Finset Point) (keep : PreservesSelections I (J) sel next) (csp : ℕ)
    (inner : Reg→Word) (outer : Fin (R+R)→Word) (P : Routine Width F) (start : WorkingStore) {work peak}
    (prefix_ : P.Runs start ((s.extend inner).extend outer) work peak) :
    let Q := appendRepairs d P
    ∃(res : CallResult (wideInterface Q).machine.State) (loc : LocatorTable),
      (wideInterface Q).evaluates (Q.state Q.first start) res ∧
      post.Renewed res.state.heap room dir addr ∧ input.Returned res.state.heap ∧
      loc.Valid (J) ∧ (∀q∈(J).visible,(wideInterface Q).read res.state (loc.locate q)=some q) ∧
      (∀q∈(J).points,loc.locate q=post.loc q) ∧
      res.output=(I.report (J)).map loc.locate ∧
      (∀q∈I.visible,q∈(J).visible → loc.locate q=locate es q) ∧
      (basesOf A B).update (basesOf (post.chain false) (post.chain true)) I d p (xs.map fun c => (c.point,c.base)) ∧
      res.time+repairPotential (J) next csp≤work+repairPotential I sel csp+repairConstant csp*(1+L.length+res.output.length) ∧
      res.peak≤max peak (s.size+4+res.output.length) ∧
      res.state.heap.keys.card+I.eventSet.card+5+(bankIds post.bank).length+born.length=s.size+(J).eventSet.card := by
  let Q := appendRepairs d P
  obtain ⟨res,exec,output,ret,stable,cost,height⟩ := input.evaluation rep legal gone gp gp' ex ex' packet fingers
    sel next keep csp inner outer P start prefix_
  have restored := ret.renew rep legal gone gp gp' ex ex' packet marks
  let loc : LocatorTable := ⟨post.loc,(wideInterface Q).read res.state⟩
  let z := reportProgram.state reportProgram.first (smallMemory (Q.memory res.state))
  have rd : loc.Valid (J) := ret.entry.read_wide (t:=z) reportProgram
  obtain ⟨_,tab⟩ := rep.ready
  obtain ⟨_,idx⟩ := ret.indexed
  obtain ⟨_,table,_⟩ := idx.table
  exact ⟨res,loc,exec,restored,ret,rd,rd,fun _ _ => rfl,output,stable,post.source_bases tab table,cost,height,
    ret.balance tab.legal legal gp gp' ex ex'⟩

end DCH.Merger.Physical.PaperReplace
