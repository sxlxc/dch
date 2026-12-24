module

public import DCH.Merger.Machine.ReplaceBatchPairs

/-! From the history of the actual queue drain, recover the two
endpoint slots on the public return heap. A slot is still accessible
after reclamation, reindexing and report stitching. -/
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

theorem BridgeEntry.DispatchInput.Result.Drained.Reindexed.Returned.paired
    (ret : published.Returned h) (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition (J).points) (ex : exclusive (J)) (layout : RetirementLayout post prior room)
    (before : ArcState I (J) (ctx_) u.heap)
    (stay : ∀e,PublicArc (J) e → Unvisited I (J) p e → ResidentPair (J) post.chain room u.heap e) :
    (∀q∈(J).points,∀f,(∀e,PublicArc (J) e → q≠endpointOf e f) → read h (room q f) 0=some .nil) ∧
    ∀e,PublicArc (J) e → ResidentPair (J) post.chain room h e := by
  obtain ⟨h₁,h₂,h₃,_,_,_,fin,ray,last,final⟩ := done_.history
  have lo : (ctx_).lo.map Cell.point=post.guards.left.getLast? := by
    change (post.guards.left.getLast?.map ent.oldCell).map Cell.point=_
    cases post.guards.left.getLast? <;> rfl
  have hi : (ctx_).hi.map Cell.point=post.guards.right.head? := by
    change (post.guards.right.head?.map ent.oldCell).map Cell.point=_
    cases post.guards.right.head? <;> rfl
  have facts : ArcLayout (J) (ctx_) :=
    ⟨fun q mq b mb => ent.unique q (post.coord_of_point mq) b (post.coord_of_point mb),ret.entry.sources.points,ex⟩
  obtain ⟨pass,pairs⟩ := batch_pairs fin ray last legal gone post.guards.publicCut gp facts lo hi run.queue run.current run.rayLayout before
  have read_ (q) (mq : q∈(J).points) (f) (j : Fin 9) (mj : j.val<3) :
      read h (room q f) j=read h₃ (room q f) j := by
    rw [ret.roomFrame _ mq,published.frame _ _ (.inr (by simp;omega))]
    simp [final,FingerTree.Code.read,eraseAll_lookup,run.room_kept layout mq f]
  refine ⟨fun q mq f off => (read_ q mq f 0 (by decide)).trans (pass.state.vacant q mq f off),?_⟩
  intro e m
  have held := (pairs e m).elim id (fun quiet => pass.keep e m (stay e m quiet))
  exact held.copy (fun f => read_ _ (upperVertices_subset _ (m.endpoint f)) f)

theorem BridgeEntry.DispatchInput.Result.Drained.Reindexed.Returned.arcs
    (ret : published.Returned h) (rep : before_) (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition (J).points) (ex : exclusive (J)) (layout : RetirementLayout post prior room)
    (before : ArcState I (J) (ctx_) u.heap)
    (stay : ∀e,PublicArc (J) e → Unvisited I (J) p e → ResidentPair (J) post.chain room u.heap e)
    {regs : Fin 10→Word} {es' : List Item}
    (table : SharedHandle.Creation.Ready ⟨regs,h⟩ (J) root l r (post.chain false) (post.chain true) es')
    (agree : ∀q∈(post.chain false++post.chain true).map Cell.point,locate es' q=post.loc q) :
    ∃next : Atlas (J) newSrc,next.Stored h (locate es') room := by
  obtain ⟨vacant,pairs⟩ := ret.paired legal gone gp ex layout before stay
  obtain ⟨regs₀,old_⟩ := rep.ready
  have same : newSrc=post.chain := by funext g;cases g <;> rfl
  have point (g) (c) (m : c∈newSrc g) : c.point∈(J).points :=
    side_union (J) g ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr (table.side_points g ▸ List.mem_map_of_mem m))
  refine archive_of_pairs table.side_points ex ?_ ?_ (fun g c m => vacant _ (point g c m)) (same.symm ▸ pairs)
  · intro g c m
    have mp := point g c m
    have ports := done_.rooms legal.result gp ex layout old_ atlas rep.arcs rep.private_ _ mp
    refine ⟨?_,?_,fun f => (ret.keys.trans published.keys).symm ▸ ports.resident f⟩
    · rw [agree c.point (post.coord_of_point mp),ret.exact_]
      exact (post.edit_frame legal gone _ _ 7 (.inr (by decide))).trans ((published.frame _ _ (.inr (by decide))).trans ports.first)
    · exact (ret.roomFrame _ mp _ _).trans ((published.frame _ _ (.inr (by decide))).trans ports.second)
  · intro g c m
    obtain ⟨i,mi,oc,_,id⟩ := table.members m
    rw [id];exact (table.refs i mi).2.1 g c oc

end DCH.Merger.Physical.PaperReplace
