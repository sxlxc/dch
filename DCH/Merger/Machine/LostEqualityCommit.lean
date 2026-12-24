module

public import DCH.Merger.Machine.LostEqualityPublishedWindows
public import DCH.Merger.Machine.LostEqualityQueueFrame
public import DCH.Merger.Machine.LostEqualityAddressed

/-! Publish the represented certificate archive, renew line 16, and return
the two finite bridge queues from the same local windows in one execution. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open Historical Overlay GuardIndex CertificateEventDelta Set PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode LostEquality
open CertificateDifference (addresses)
open scoped Classical
variable {I : Inputs} {d : Bool} {p : Point} {L : List Point}
local notation "J" => Inputs.replace I d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

def saveHeads : Code := .seq (assign (.copy 52 92)) (assign (.copy 55 93))
def restoreHeads : Code := .seq (assign (.copy 92 52)) (assign (.copy 93 55))
def commitArchive (side : Bool) : Routine R F := .seq 5 (saveHeads.code 5) (.seq 5 (maintain side)
  (.seq 5 (restoreHeads.code 5) localDelta))

/-- The predecessor thread, owner stamps, lost-equality slots and
two output queues exhaust the writes that survive the comparison. -/
structure CommitWrites (h k : Storage) (P : Set ℕ) (prev : ℕ) (stamps : Stamps)
    (qs : List CertificateDifference.Row) (side : Bool) : Prop where
  frame : ∀i f,(i∉P ∨ f.val<4 ∨ 7<f.val) → (i≠prev ∨ f≠1) →
    (i∉stamps.map Prod.snd ∨ f≠8) → (i∉addresses qs ∨ f≠1 ∧ f≠4) → read k i f=read h i f
  outside : ∀r∈qs,r.1∉P
  refs : RefsKept h k
  opposite : ∀i∈P,∀g,read k i (field (!side) g)=read h i (field (!side) g)

theorem commit_archive (ok : I.Legal) (legal : LegalReplace I d p L)
    (gi : GeneralPosition I.points) (gj : GeneralPosition (J).points)
    (di : Disjoint I.left.toFinset I.right.toFinset) (dj : Disjoint (J).left.toFinset (J).right.toFinset)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    {G : Finset Shortcut} {table : CandidateTable S} {a b c e : SiteEnd S V G}
    {whole : Sites table a b} {part : whole.Local c e} {start last : SiteEnd S T G}
    {after_ : Sites table start last} {n} (patch : ArchivePatch part after_ n)
    (first : start.point=a.point) (final_ : last.point=b.point) (width : a.point.1<b.point.1) (lo : a.point.1≤l.1) (hi : r.1≤b.point.1)
    (cutsOld : ∀k∈G,k.Local (upperClosure S) (upperClosure V)) (cuts : ∀k∈G,k.Local (upperClosure S) (upperClosure T))
    (dom : ∀x∈Icc a.point.1 b.point.1,InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (s : Mem) (faces nextFaces pub : Point→EndRow) (wings : SharedWings patch faces nextFaces)
    (owner : SiteKey→ℕ) {root xs P D loc room side}
    (prior : MarkedSites s.heap faces pub owner whole root xs P D loc room side)
    (w : Window (fun e => faces e.point) patch.old.localPart s.heap P loc room) (parts : xs=w.before++w.middle++w.after_)
    (middle : List SiteRow) (stamps : Stamps) (image : SiteImage (fun e => nextFaces e.point) patch.window.live middle)
    (segment : Segment s.heap (rowHead w.after_) middle) (marks : Marks s.heap P pub (patch.window.live.records.map ownerKey) middle)
    (data : ∀v∈middle,v.Private P ∧ contents s.heap loc room v)
    (cols : ∀q,(faces q).column=q.1) (cols' : ∀q,(nextFaces q).column=q.1) (pubCols : ∀q,(pub q).column=q.1)
    (oldEdges : ∀g : EdgeEquality S V G,Facing g (faces g.point).pair) (newEdges : ∀g : EdgeEquality S T G,Facing g (nextFaces g.point).pair)
    (live : ∀q∈D,room q∈s.heap.keys) (unique : ∀x∈V∪T,∀y∈D,room x=room y → x=y)
    (private_ : ∀q,room q∈P) (public_ : ∀q,loc q∉P)
    (owners : stamps.map Prod.snd=patch.window.live.records.map (fun z => owner (ownerKey z))) (cells : stamps.map Prod.fst=middle.map SiteRow.addr)
    (separate : ((start::after_.records).map (fun z => owner (ownerKey z))).Nodup)
    (stamped : StampRows s.heap (rowHead w.after_) stamps) (space : (root::(w.before++middle++w.after_).map SiteRow.addr).Nodup)
    (cur : s.reg 52=headTo (rowHead w.after_) w.middle) (end_ : s.reg 55=rowHead w.after_)
    (cur' : s.reg 62=headTo (rowHead w.after_) middle) (end' : s.reg 63=rowHead w.after_) (pred_ : s.reg 68=.ptr (predecessor root w.before))
    (null : s.reg 44=.nil) (z : s.reg 54=.scalar 0) (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    {phaseWork bank limit : ℕ} (budget : PublicationBudget patch.old.localPart.live.records.length patch.window.live.records.length phaseWork bank limit) :
    let work := 202*w.middle.length+212*middle.length+124
    ∃(t : Mem) (lost born : List CertificateDifference.Row),(commitArchive side).Runs s t work (s.size+w.middle.length+middle.length) ∧
      MarkedSites t.heap nextFaces pub owner after_ root (w.before++middle++w.after_) P D loc room side ∧
      RepairBatch.AddressedDelta I J t lost born (!d) ∧ CertificateDifference.Stream t.heap born ∧
      (∀r∈lost++born,r.1=(pub (atColumn S r.2).point).addr) ∧ t.heap.keys=s.heap.keys ∧
      t.reg 0=s.reg 0 ∧ t.reg 3=s.reg 3 ∧ t.reg 5=.nil ∧ t.reg 19=.scalar 0 ∧ t.reg 49=s.reg 49 ∧
      phaseWork+work+213*bank≤213*limit+41416 ∧
      CommitWrites s.heap t.heap P (predecessor root w.before) stamps (lost++born) side := by
  let a := (s.put 92 (s.reg 52)).put 93 (s.reg 55)
  have save : saveHeads.exec s=some a := rfl
  obtain ⟨u,change_,resident,opposite,keys,_,frame,refs,regs⟩ := publish_archive patch faces nextFaces wings owner a prior.resident w parts
    middle stamps image segment data cols cols' oldEdges newEdges live unique private_ public_ owners cells separate stamped space cur end_ cur' end' pred_ null z budget
  let b := (u.put 52 (u.reg 92)).put 55 (u.reg 93)
  have restore : restoreHeads.exec u=some b := rfl
  have held {j : Reg} (safe : preserved j) (notEnd : j≠55) (notStamp : j∉[64,65,66,67]) := regs j safe notEnd notStamp
  have thin (i : ℕ) (f : Fin F) (range : i∉P ∨ f.val<4 ∨ 7<f.val) (n : f≠1) (e : f≠8) : read b.heap i f=read s.heap i f :=
    frame i f range (.inr n) (.inr e)
  have renewed : MarkedSites b.heap nextFaces pub owner after_ root (w.before++middle++w.after_) P D loc room side :=
    MarkedSites.splice patch w (parts ▸ prior) marks resident thin refs
  have oldSeg := retired_segment root w.before w.middle w.after_ w.links (fun v m => (w.private_ v m).1)
    (parts ▸ prior.resident.unique) (fun i f a b n => frame i f a b (.inr n))
  have newSeg := segment_of_stream b.heap w.before middle w.after_ resident.directory.links (List.nodup_cons.mp space).2
  have oldMark := (w.markers (parts ▸ prior.marks)).2.1.imp (fun _ _ mark => mark.kept thin refs)
  have newMark := marks.imp (fun _ _ mark => mark.kept thin refs)
  obtain ⟨t,lost,born,delta,out,stream,located,finalKeys,deltaFrame,previous,following,nul,ze,pivot,_,reference,typed⟩ :=
    addressed_delta ok legal gi gj di dj edit left right patch first final_ width lo hi cutsOld cuts dom b P pub pubCols w.middle middle
      (rowHead w.after_) (rowHead w.after_) oldSeg oldMark newSeg newMark
      ((held (j:=92) (by unfold preserved safe;decide) (by decide) (by decide)).trans cur)
      ((held (j:=93) (by unfold preserved safe;decide) (by decide) (by decide)).trans end_)
      ((held (j:=62) (by unfold preserved safe;decide) (by decide) (by decide)).trans cur')
      ((held (j:=63) (by unfold preserved safe;decide) (by decide) (by decide)).trans end')
      ((held (j:=5) (by unfold preserved safe;decide) (by decide) (by decide)).trans nil_)
      ((held (j:=19) (by unfold preserved safe;decide) (by decide) (by decide)).trans zero) budget
  have write : EqualityWrites b.heap t.heap P (lost++born) :=
    ⟨finalKeys,by simpa only [CertificateDifference.addresses,List.map_append] using deltaFrame,typed,reference⟩
  have both := Routine.seq_runs 5 (saveHeads.sound 5 save).1 (Routine.seq_runs 5 change_
    (Routine.seq_runs 5 (restoreHeads.sound 5 restore).1 delta))
  have size : u.size=s.size := congrArg Finset.card keys
  have bill := budget.withRows 202 212
  rw [←w.changed.length_eq,←image.length_eq] at bill
  refine ⟨t,lost,born,both.mono ?_ ?_,write.archive renewed private_,out,stream,located,finalKeys.trans keys,
    previous.trans (held (j:=0) (by unfold preserved safe;decide) (by decide) (by decide)),
    following.trans (held (j:=3) (by unfold preserved safe;decide) (by decide) (by decide)),nul,ze,
    pivot.trans (held (j:=49) (by unfold preserved safe;decide) (by decide) (by decide)),?_,
    fun i f range pred stamp queue => (write.frame i f queue).trans (frame i f range pred stamp),
    fun _ m => (write.rows _ m).1,fun _ h => reference _ (refs _ h),?_⟩
  · change 3+1+(63*w.middle.length+73*middle.length+24+1+(3+1+(139*(w.middle.length+middle.length)+91)))≤_
    omega
  · change max s.size (max s.size (max u.size (u.size+w.middle.length+middle.length)))≤_;rw [size];omega
  · omega

  · intro i mi g
    refine (write.frame i _ (.inl ?_)).trans (opposite i g)
    intro m
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    exact (write.rows _ mz).1 mi

end DCH.Merger.Physical.PaperReplace.EqualityIndex
