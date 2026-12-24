module

public import DCH.Merger.Machine.ReplaceArcOwners

/-! Derive the initial slot invariant from the pre-splice archive,
the purge, and the two private rooms on each new handle. The search
pass can only inherit old records at edges with surviving endpoints. -/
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

theorem BridgeImage.coords (rep : before_) {q} :
    q∈(A++B).map Cell.point ↔ q∈I.points := by
  obtain ⟨_,tab⟩ := rep.ready
  simp [Inputs.points,←tab.left,←tab.right]

theorem BridgeEntry.DispatchInput.Result.start_arcs
    (run : arg.Result u qs now) (rep : before_) (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (prior_ : arg.PriorFields) (marks : CutMarks was v.heap A B p (atlas.data p) prior room) :
    ArcState I (J) (ctx_) u.heap := by
  obtain ⟨_,tab⟩ := rep.ready
  constructor
  · intro e old_ cur g left right
    apply post.surviving_terminals atlas rep.arcs tab.side_points _ gone ex' old_.1 old_.2 cur.1 left right
    intro q mq f w rd
    exact (run.slot_before prior_ q f 2 (by decide)).trans (ent.readRoom q mq f 2 (by decide) _ rd)
  · intro q mq f off
    refine (run.slot_before prior_ q f 0 (by decide)).trans ?_
    by_cases old_ : q∈(A++B).map Cell.point
    · rw [marks _ old_]
      split
      · rfl
      next uncut =>
        cases seen : atlas.data q f with
        | none => exact (atlas_slots_at _ rep.arcs old_).empty f seen
        | some a =>
          obtain ⟨e,arc,owner,_⟩ := tagged_slot atlas tab.side_points ex (rep.coords.mp old_) seen
          have away : endpointOf e f≠p := fun eq => gone ((owner.trans eq) ▸ mq)
          have other : endpointOf e (!f)≠p := by
            intro eq
            have hit := arc.cut atlas tab.side_points prior f
            rw [eq,←owner] at hit
            exact uncut hit
          have ne (g) : endpointOf e g≠p := by
            by_cases same : g=f
            · exact same ▸ away
            have flip : g=(!f) := by cases g <;> cases f <;> simp_all only [not_true_eq_false,Bool.not_true,Bool.not_false]
            exact flip ▸ other
          exact (off e (arc.survives legal ex' (ne true) (ne false)) owner).elim
    · exact (ent.newRooms q (post.coord_of_point mq) old_).1 f

theorem BridgeEntry.DispatchInput.Result.surviving_pair
    (run : arg.Result u qs now) (rep : before_) (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (ex : exclusive I) (prior_ : arg.PriorFields) (marks : CutMarks was v.heap A B p (atlas.data p) prior room)
    {e} (old_ : PublicArc I e) (cur : PublicArc (J) e) :
    ∃g out inc,GapRows I (fun b => cells b A B) e g out inc ∧
      (out.atRow (room e.1 true)).Stored u.heap ∧ (inc.atRow (room e.2 false)).Stored u.heap := by
  obtain ⟨_,tab⟩ := rep.ready
  obtain ⟨g,out,inc,rows,left,right⟩ := old_.rows atlas tab.side_points
  have ne (f) : endpointOf e f≠p := fun eq => gone ((congrArg (fun a => a∈(J).points) eq).mp
    (upperVertices_subset _ (cur.endpoint f)))
  have avoid := old_.uncut atlas tab.side_points ex prior
    (fun a ma b mb => rep.unique _ (rep.coords.mpr ma) _ (rep.coords.mpr mb))
    (upperVertices_subset _ (mem_upperChain.mp legal.exposed)) ne
  have stored (f : Bool) (data : Data) (hit : atlas.data (endpointOf e f) f=some data) :
      (data.atRow (room (endpointOf e f) f)).Stored u.heap := by
    let q := endpointOf e f
    have mq : q∈(A++B).map Cell.point := rep.coords.mpr (upperVertices_subset _ (old_.endpoint f))
    have st := (atlas_slots_at _ rep.arcs mq).used f data hit
    have mark := marks q mq f
    rw [ite_eq_right (avoid f)] at mark
    exact ⟨(run.slot_before prior_ q f 0 (by decide)).trans (mark.trans st.edit),
      (run.slot_before prior_ q f 1 (by decide)).trans (ent.readRoom q mq f 1 (by decide) _ st.keep),
      (run.slot_before prior_ q f 2 (by decide)).trans (ent.readRoom q mq f 2 (by decide) _ st.target)⟩
  exact ⟨g,out,inc,rows,stored true out left,stored false inc right⟩

end DCH.Merger.Physical.PaperReplace
