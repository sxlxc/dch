module

public import DCH.Merger.Machine.ReplaceSlotFrame

/-! The successor bridge image and the marked certificate use the
same locator table, ray directory and public event addresses. Recover
source routing from the new chains after the public list edits. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

variable {s : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room} {atlas : Atlas I (fun g => cells g A B)}
local notation "before_" => BridgeImage was I root l r A B es prior dir addr old atlas

variable {k : Mem} {P : Set ℕ} {prev : ℕ} {stamps : Stamps} {pub : Point→EndRow}
  {h : Storage} {dest : Tagged→ℕ} {input : ent.MarkedDelta k dir addr old lost born}
local notation "nextSrc" => fun g => cells g (post.chain false) (post.chain true)

theorem BridgeImage.route (rep : before_) {q} (m : q∈A++B) :
    Routing was (locate es) (fun x => prior x true) q := by
  obtain ⟨_,tab⟩ := rep.ready
  obtain ⟨g,mem⟩ : ∃g,q∈cells g A B := (List.mem_append.mp m).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  have pay : HasPayload was q := (List.mem_append.mp m).elim
    (fun h => Chain.hasPayload tab.roots.leftSource.cells h) (fun h => Chain.hasPayload tab.roots.rightSource.cells h)
  have sl := rep.arcs.slots g q mem
  exact ⟨pay,rep.arcs.backlink g q mem,sl.first,Retained.read_live sl.second⟩

structure SharedFrame (post : SplicePost was t I d p L root l r A B es xs slots)
    (k h : Storage) (room : Point→Bool→ℕ) (dir : ℕ) (addr dest : Tagged→ℕ)
    (born : List Row) (pub : Point→EndRow) : Prop where
  private_ : ∀j,post.SitePrivate room dir addr born j → j∈k.keys →
    j∈h.keys ∧ (∀f,read h j f=read k j f) ∧ (∀a∈(J).eventSet,j≠dest a)
  slots : ∀q∈(J).points,∀f : Fin F,4≤f.val → read h (room q true) f=read k (room q true) f
  event : ∀a∈finiteTags (J),(pub a.point).addr=dest a ∧
    (Column k (dest a,a.point.1) → RefAt k (dest a) → Column h (dest a,a.point.1) ∧ RefAt h (dest a))
  rootLink : ∀a∈finiteTags (J),∀w,read k (dest a) 8=some w → read h (dest a) 8=some w
  paths : ∀q∈post.chain false++post.chain true,Routing h post.loc (fun x => room x true) q

theorem BridgeEntry.MarkedDelta.Returned.shared (ret : input.Returned h)
    (rep : before_) (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (packet : PublicBases I xs dir addr)
    (marks : CutMarks was v.heap A B p (atlas.data p) prior room)
    (rows : ent.Boundaries s dir addr pub)
    (pass : Committed I (J) d s k P prev stamps pub lost born) :
    ∃ (es' : List Item) (dest : Tagged→ℕ) (now : Ray→Option RayRow) (next : Atlas (J) nextSrc),
      BridgeImage h (J) root l r (post.chain false) (post.chain true) es' room dir dest now next ∧
      (∀q∈(J).points,locate es' q=post.loc q) ∧
      (∀a∈I.eventSet,a∈(J).eventSet → dest a=addr a) ∧ SharedFrame post k.heap h room dir addr dest born pub := by
  obtain ⟨_,table⟩ := rep.ready
  have layout := ent.retirement_facts table legal gone atlas rep.arcs rep.private_ rep.unique
  have protect := ent.protected_events table legal gp ex rep.events packet
  obtain ⟨w,keys,reads,arg,call⟩ := ret.trace
  have prior_ := input.before protect rep.events arg reads
  obtain ⟨u,y,z,qs,now,dest,run,done_,published,back⟩ := call.trace
  obtain ⟨es',next,rep',agree⟩ := back.renew_at rep legal gone gp gp' ex ex' layout prior_ marks
  refine ⟨es',dest,now,next,rep',agree,published.next.common,?_,?_,?_,?_,?_⟩
  · intro j pr live
    obtain ⟨live',copy,ne⟩ := back.site table.legal legal gone gp gp' ex ex' layout pr (keys.symm ▸ live)
    exact ⟨live',fun f => (copy f).trans (reads j f (.inl pr.directory)),ne⟩
  · intro q m f mf
    exact (back.owner_room table.legal legal gp gp' ex ex' layout m f mf).trans
      (reads _ _ (.inl (arg.rows.slots q true).2))
  · intro a ma
    refine ⟨published.current_name legal gp' ex' rows.located (fun _ m => pass.named _ (List.mem_append_right _ m)) a ma,?_⟩
    intro col ref
    have hit := (Finset.mem_filter.mp ma).1
    have off := (rep'.events.allocated legal.result gp' ex' a hit).2.1
    have same (f) := reads (dest a) f (.inl off)
    obtain ⟨b,pos,num,den⟩ := col
    exact back.current_column table.legal legal gone gp gp' ex ex' layout hit
      ⟨b,pos,(same 0).trans num,(same 7).trans den⟩ (ref.copy (same 1))
  · intro a ma word_ rd
    have hit := (Finset.mem_filter.mp ma).1
    have off := (rep'.events.allocated legal.result gp' ex' a hit).2.1
    have atEntry := (reads (dest a) 8 (.inl off)).trans rd
    have held := published.event_kept table.legal legal gp gp' ex ex' layout a hit
    exact (back.copy_before legal gone gp' ex' held 8 (.inr (by decide))).trans
      ((run.frame _ (Retained.read_live atEntry) _ (.inl off) (.inr (by decide))
        (.inr (by decide)) (.inr (by decide)) (.inr (by decide))).trans atEntry)
  · intro q m
    have current : q.point∈(J).points := by
      have mem := List.mem_map_of_mem (f:=Cell.point) m
      obtain ⟨_,nextTable⟩ := rep'.ready
      rw [List.map_append,nextTable.left,nextTable.right] at mem
      simpa only [Inputs.points,Finset.mem_union,List.mem_toFinset,List.mem_append] using mem
    have rr := rep'.route m
    exact ⟨rr.payload,agree _ current ▸ rr.backlink,agree _ current ▸ rr.target,rr.live⟩

end DCH.Merger.Physical.PaperReplace
