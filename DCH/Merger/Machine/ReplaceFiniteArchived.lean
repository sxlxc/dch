module

public import DCH.Merger.Machine.BridgeFiniteAtlasPacket
public import DCH.Merger.Machine.ReplaceBatchEntry

/-! Derive both old support starts and the edited source window from the
represented pre-splice merger, including the detached pivot's two guards. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan Overlay CertificateDifference
open SupportSeek
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {dir l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L dir l r A B es xs slots} {prior room : Point→Bool→ℕ}

theorem BridgeEntry.archived_packet (ent : BridgeEntry post prior v room) {regs}
    (old : Ready ⟨regs,was⟩ I dir l r A B es) (edit : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (ex : exclusive I)
    (atlas : Atlas I (fun g => cells g A B)) (arcs : atlas.Stored was (locate es) prior)
    (queues : Bool→List RetiredEntry) {s : Mem} (frame : ent.SearchFrame s)
    (addr : Tagged→ℕ) {z : Tagged} {g : Bool} (incident : z∈finiteIncident I p g)
    (column : Column s.heap (addr z,z.point.1)) (enc : NativePartners.Linked s.heap post.loc I.left.toFinset I.right.toFinset false (addr z) z)
    (private_ : ∀u f,room u f≠addr z)
    (facing : ∀q∈I.visible,∀b,read s.heap (room q b) 1=read v.heap (room q b) 1)
    (pivot : read s.heap (post.loc p) (SharedHandle.side d)=read v.heap (post.loc p) (SharedHandle.side d))
    (guard_ : read s.heap post.guards.old.addr (guardField g)=read v.heap post.guards.old.addr (guardField g)) :
    let W := ent.context queues
    ∃P : SupportSeek.Packet W I d g z addr L.length,P.At s ∧
      ∃c∈cells (!d) A B,EndpointIndex.Contacts s.heap post.loc room g (RequestQueue.partner I z) c := by
  let W := ent.context queues
  let e := RequestQueue.partner I z
  let u := post.guards
  have wasHere : u.old∈cells d A B := (congrArg (fun zs => u.old∈zs) u.source).mpr (List.mem_append_right _ List.mem_cons_self)
  have wasPoint (q) (hq : q∈upperVertices I.points) := ready_visible_coord old (mem_upperChain.mpr hq)
  have rooms (q) (hq : q∈upperVertices I.points) := frame.carry q (.inl (mem_upperChain.mpr hq)) (ent.oldRooms q (wasPoint q hq))
  obtain ⟨seen,finite,_⟩ := Finset.mem_filter.mp incident
  have rel := RequestQueue.partner_spec old.legal gp ex seen
  have el : e.1∈upperVertices I.points := rel.1.1
  have er : e.2∈upperVertices I.points := rel.1.2.1
  have pe : EndpointIndex.pivotEnd g e=p := (EndpointIndex.incident_iff old.legal gp ex seen finite).mp incident
  have unchanged : post.chain (!d)=cells (!d) A B := by cases d <;> rfl
  obtain ⟨a,b,c,cm,am,⟨res⟩,aRead,bRead,cRead,cp⟩ :=
    from_atlas old.legal edit gp ex old.side_points unchanged atlas arcs incident
  have new_ : post.chain d=u.before++xs++u.after_ := by simp [SplicePost.chain,patched,u]
  have before_ : oriented g (cells d A B)=orientedPre g u.before u.after_++u.old::orientedPost g u.before u.after_ := by
    apply (congrArg (oriented g) u.source).trans
    cases g <;> simp [oriented,orientedPre,orientedPost,List.append_assoc]
  have ids : (cells d A B).map Cell.addr |>.Nodup := by
    cases d <;> first | exact old.roots.leftSource.unique.tail | exact old.roots.rightSource.unique.tail
  have unique : (if g then a.addr else b.addr)=u.old.addr → (if g then a else b)=u.old := by
    intro h
    exact List.inj_on_of_nodup_map ids am wasHere (by cases g <;> exact h)
  let P : SupportSeek.Packet W I d g z addr L.length :=
    ⟨cells d A B,orientedPre g u.before u.after_,oriented g xs,orientedPost g u.before u.after_,u.old,a,b,res,before_,
      (congrArg (oriented g) new_).trans (orient_splice g u.before xs u.after_),
      by cases g <;> simp [oriented,←post.packetPoints],
      oriented_sort ((old.side_points d).trans (old.legal.side_canonical d)) g,unique⟩
  have endP : (if g then post.loc e.1 else post.loc e.2)=post.loc p := by cases g <;> exact congrArg post.loc pe
  have idx := EndpointIndex.stored_of_linked old.legal gp ex seen enc rooms
  have readRoom (q) (mem : q∈upperVertices I.points) (k : Bool) {w}
      (rd : read was (prior q k) 1=some w) : read s.heap (room q k) 1=some w :=
    (facing q (mem_upperChain.mpr mem) k).trans (ent.readRoom q (wasPoint q mem) k 1 (by decide) w rd)
  have live := Retained.read_live post.retiring.2.2.1
  have onGuard : read s.heap u.old.addr (guardField g)=some (word (orientedPre g u.before u.after_).getLast?) := by
    rw [guard_,ent.foreign _ live _ (by cases g <;> decide) (.inl (by cases g <;> decide))]
    cases g
    · simpa [orientedPre,guardField,u] using post.detached.2
    · exact post.detached.1
  have cp' : c∈post.chain (!d) := unchanged ▸ cm
  refine ⟨P,⟨idx,readRoom _ er false aRead,readRoom _ el true bRead,?_,onGuard,column,private_⟩,c,cm,?_⟩
  · change read s.heap (if g then post.loc e.1 else post.loc e.2) (SharedHandle.side d)=_
    rw [endP,pivot];exact ent.pivot.1
  · let other := EndpointIndex.opposite g e
    have om : other∈upperVertices I.points := by cases g;exact el;exact er
    have hit := (frame.pair p (.inl edit.exposed)).2.2.1 g
    have cell : c.addr∈ent.gapContext.sourceIds (!d) := .tail _ (List.mem_append_left _ (List.mem_map_of_mem (f:=Cell.addr) cp'))
    have back := (frame.source (!d) _ cell 2 (by decide)).trans (ent.scene.back (!d) c cp')
    have roomP := rooms p (mem_upperChain.mp edit.exposed)
    refine ⟨pe ▸ roomP.second,?_,cp ▸ back,rooms other om,pe ▸ roomP.resident false⟩
    rw [pe];exact hit.trans (ent.readRoom p (wasPoint p (mem_upperChain.mp edit.exposed)) g 2 (by decide) _ cRead)

end DCH.Merger.Physical.PaperReplace
