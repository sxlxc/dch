module

public import DCH.Merger.Machine.ReplaceQuietFaces
public import DCH.Merger.Machine.ReplacePairReturn

/-! Retain the two live descriptors of an unvisited mixed edge.
The completed archive uses only old records and actual writes. -/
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

theorem BridgeEntry.DispatchInput.Result.quiet (run : arg.Result u qs now)
    (rep : before_) (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (prior_ : arg.PriorFields) (marks : CutMarks was v.heap A B p (atlas.data p) prior room)
    (e) (cur : PublicArc (J) e) (quiet : Unvisited I (J) p e) :
    ResidentPair (J) post.chain room u.heap e := by
  obtain ⟨_,tab⟩ := rep.ready
  have past := quiet.common legal tab.legal gp gp' ex ex'
  obtain ⟨g,out,inc,rows,l,r⟩ := run.surviving_pair rep legal gone ex prior_ marks past cur
  have own {b c} (m : c∈cells b A B) : c.point∈(I.side b).toFinset :=
    List.mem_toFinset.mpr (tab.side_points b ▸ List.mem_map_of_mem m)
  have ls : e.1∈(I.side g).toFinset := rows.right ▸ own rows.incomingCells.2.2
  have rt : e.2∈(I.side (!g)).toFinset := rows.left ▸ own rows.outgoingCells.2.2
  have face {a b : Point} := quiet.faces tab.legal legal gone gp gp' ex ex' cur g (a:=a) (b:=b) ls rt
  have outGeom := face (a:=out.facing.point) (b:=out.other.point) (by
    simpa only [rows.left,ite_true] using rows.outgoing.event)
  have inGeom := face (a:=inc.other.point) (b:=inc.facing.point) (by
    simpa only [rows.right,Bool.false_eq_true,ite_false] using rows.incoming.event)
  have nl : e.1≠p := fun eq => gone ((congrArg (fun a => a∈(J).points) eq).mp (upperVertices_subset _ cur.1.1))
  have nr : e.2≠p := fun eq => gone ((congrArg (fun a => a∈(J).points) eq).mp (upperVertices_subset _ cur.1.2.1))
  have left := (retainedSide (p:=p) (upperVertices_subset _ past.1.1) nl ex' g).2 (List.mem_toFinset.mp ls)
  have right := (retainedSide (p:=p) (upperVertices_subset _ past.1.2.1) nr ex' (!g)).2 (List.mem_toFinset.mp rt)
  have adj : Adjacent (upperVertices (((J).side g).toFinset∪((J).side (!g)).toFinset : Finset Point)) e.1 e.2 :=
    (side_union (J) g) ▸ cur.1
  refine ⟨g,out,inc,?_,l,r⟩
  exact ⟨rows.left,rows.right,⟨rows.left ▸ List.mem_toFinset.mpr right,rows.left ▸ adj,rows.left ▸ outGeom.1⟩,
    ⟨rows.right ▸ List.mem_toFinset.mpr left,rows.right ▸ adj,rows.right ▸ inGeom.1⟩,
    ⟨post.keep_shell rows.outgoingCells.1 outGeom.2.1,post.keep_shell rows.outgoingCells.2.1 outGeom.2.2,
      post.keep_shell rows.outgoingCells.2.2 (rows.left ▸ nr)⟩,
    ⟨post.keep_shell rows.incomingCells.1 inGeom.2.2,post.keep_shell rows.incomingCells.2.1 inGeom.2.1,
      post.keep_shell rows.incomingCells.2.2 (rows.right ▸ nl)⟩⟩

end DCH.Merger.Physical.PaperReplace
