module

public import DCH.Merger.Machine.LostEqualityArchivePatch
public import DCH.Merger.ReestablishPublicationWork
public import DCH.Merger.Machine.LostEqualityRecordType

/-! Renew the full resident line-16 index after the local site stream has
been emitted. The successor is accepted by the same directory and sweep
invariants on the next call. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open Historical PointerMachine FingerTree.Code SourceSplice BridgeCode LostEquality
open scoped Classical
variable {S V T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "Old" => SiteEnd S V G
local notation "New" => SiteEnd S T G

structure ResidentSites (h : Storage) (ends : Point→EndRow) (guard : (Point ⊕ Point)→ℕ)
    {a b : Old} (ss : Sites table a b) (first : ℕ) (xs : List SiteRow)
    (P : Set ℕ) (D : Set Point) (loc room : Point→ℕ) (side : Bool) : Prop where
  image : SiteImage (fun e => ends e.point) ss xs
  directory : Directory h (fun e => guard (ownerKey e)) ss first xs
  unique : (first::xs.map SiteRow.addr).Nodup
  data : ∀v∈xs, v.Private P ∧ contents h loc room v
  incidence : Cache h D room side (logOf (fun e => ends e.point) ss)

/-- Both boundary handles returned by the repair still name the old
directory slots. Four pointer reads locate the detached interval. -/
theorem ResidentSites.locate {a b p q : Old} {ss : Sites table a b} {part : ss.Local p q}
    {a' b' : New} {next : Sites table a' b'} {written : ℕ} (patch : ArchivePatch part next written)
    {ends guard first xs P D loc room side} (s : Mem) (prior : ResidentSites s.heap ends guard ss first xs P D loc room side)
    (low : s.reg 60=.ptr (guard (ownerKey patch.low))) (high : s.reg 61=.ptr (guard (ownerKey patch.high))) :
    ∃ (w : Window (fun e => ends e.point) patch.old.localPart s.heap P loc room) (t : Mem),
      xs=w.before++w.middle++w.after_ ∧ (positions.code 5).Runs s t positions.cost s.size ∧ t.heap=s.heap ∧
      t.reg 52=headTo (rowHead w.after_) w.middle ∧ t.reg 55=rowHead w.after_ ∧
      t.reg 68=.ptr (predecessor first w.before) ∧ t.reg 69=.ptr (predecessor first (w.before++w.middle)) ∧
      ∀ i : Reg,i∉[52,55,68,69] → t.reg i=s.reg i := by
  obtain ⟨w,cut⟩ := Window.of_stream_split patch.old.localPart prior.image prior.directory.links
    (List.nodup_cons.mp prior.unique).2 prior.data
  obtain ⟨t,run,heap,one,two,three,four,regs⟩ := positions_run s patch.old.localPart prior.directory w cut
    (patch.lowOwner ▸ low) (patch.highOwner ▸ high)
  exact ⟨w,t,cut,run,heap,one,two,three,four,regs⟩

theorem publish_archive {a b p q : Old} {ss : Sites table a b} {part : ss.Local p q}
    {a' b' : New} {next : Sites table a' b'} {written : ℕ} (patch : ArchivePatch part next written)
    (ends nextEnds : Point→EndRow) (wings : SharedWings patch ends nextEnds) (guard : (Point ⊕ Point)→ℕ) {first xs P D loc room side} (s : Mem)
    (prior : ResidentSites s.heap ends guard ss first xs P D loc room side)
    (old : Window (fun e => ends e.point) patch.old.localPart s.heap P loc room)
    (split_ : xs=old.before++old.middle++old.after_) (middle : List SiteRow) (stamps : Stamps)
    (image : SiteImage (fun e => nextEnds e.point) patch.window.live middle)
    (links : Segment s.heap (rowHead old.after_) middle)
    (data : ∀v∈middle,v.Private P ∧ contents s.heap loc room v)
    (columns : ∀pt,(ends pt).column=pt.1) (columns' : ∀pt,(nextEnds pt).column=pt.1)
    (faces : ∀e : EdgeEquality S V G,Facing e (ends e.point).pair)
    (newFaces : ∀e : EdgeEquality S T G,Facing e (nextEnds e.point).pair)
    (live : ∀p∈D,room p∈s.heap.keys) (unique : ∀x∈V∪T,∀y∈D,room x=room y → x=y)
    (private_ : ∀q,room q∈P) (public_ : ∀q,loc q∉P)
    (ownerIds : stamps.map Prod.snd=patch.window.live.records.map (fun z => guard (ownerKey z)))
    (cellIds : stamps.map Prod.fst=middle.map SiteRow.addr)
    (distinct : ((a'::next.records).map (fun z => guard (ownerKey z))).Nodup)
    (names : StampRows s.heap (rowHead old.after_) stamps)
    (space : (first::(old.before++middle++old.after_).map SiteRow.addr).Nodup)
    (cur : s.reg 52=headTo (rowHead old.after_) old.middle) (stop : s.reg 55=rowHead old.after_)
    (cur' : s.reg 62=headTo (rowHead old.after_) middle) (stop' : s.reg 63=rowHead old.after_)
    (pred_ : s.reg 68=.ptr (predecessor first old.before)) (nil_ : s.reg 44=.nil) (zero : s.reg 54=.scalar 0)
    {phaseWork bank limit : ℕ} (budget : PublicationBudget patch.old.localPart.live.records.length patch.window.live.records.length phaseWork bank limit) :
    let work := 63*old.middle.length+73*middle.length+24
    ∃t,(maintain side).Runs s t work s.size ∧
      ResidentSites t.heap nextEnds guard next first (old.before++middle++old.after_) P D loc room side ∧
      (∀i d,read t.heap i (field (!side) d)=read s.heap i (field (!side) d)) ∧ t.heap.keys=s.heap.keys ∧
      phaseWork+work+74*bank≤74*limit+14072 ∧
      (∀i f,(i∉P ∨ f.val<4 ∨ 7<f.val) → (i≠predecessor first old.before ∨ f≠1) →
        (i∉stamps.map Prod.snd ∨ f≠8) → read t.heap i f=read s.heap i f) ∧
      RefsKept s.heap t.heap ∧ ∀j : Reg,preserved j → j≠55 → j∉[64,65,66,67] → t.reg j=s.reg j := by
  let out := reuse_window patch ends nextEnds wings old middle image links data
  obtain ⟨left,right⟩ := guard_names patch guard
  have rooms : ∀v∈old.before++old.middle++old.after_, v.Private P := fun v m => (prior.data v (split_ ▸ m)).1
  obtain ⟨t,run,cache,index,frame,keys,changed,routes,regs⟩ := maintain_run old out ⟨rfl,rfl⟩
    (fun e => columns e.point) faces (fun e => columns' e.point) newFaces live unique private_ public_ public_
    prior.incidence (fun e => guard (ownerKey e)) (fun e => guard (ownerKey e)) first (split_ ▸ prior.directory)
    rooms left right stamps ownerIds cellIds distinct names space cur stop cur' stop' pred_ nil_ zero
  have full : SiteImage (fun e => nextEnds e.point) next (old.before++middle++old.after_) := by
    have built := out.first.append (out.changed.append out.last)
    exact Eq.mpr (congrArg (fun k => SiteImage (fun e => nextEnds e.point) k (old.before++middle++old.after_)) patch.window.same)
      (by simpa only [out,reuse_window,List.append_assoc] using built)
  have after (v : SiteRow) (mem : v∈old.before++middle++old.after_) : v.Private P ∧ contents t.heap loc room v := by
    have before : v.Private P ∧ contents s.heap loc room v := by
      simp only [List.mem_append] at mem
      rcases mem with (l|c)|r
      · exact prior.data v (split_ ▸ List.mem_append_left _ (List.mem_append_left _ l))
      · exact data v c
      · exact prior.data v (split_ ▸ List.mem_append_right _ r)
    refine ⟨before.1,fun a b tag e m pair h => ?_⟩
    have both := before.2 a b tag e m pair h
    exact ⟨routes _ both.1,routes _ both.2⟩
  have bill := budget.withRows 63 73
  dsimp only
  rw [old.changed.length_eq,image.length_eq]
  have references : RefsKept s.heap t.heap := by
    intro i oldRef
    by_cases hit : i=predecessor first old.before
    · obtain rfl := hit
      exact ⟨(middle++old.after_).head?.map SiteRow.addr,predecessor_link first old.before (middle++old.after_)
        (by simpa only [out,reuse_window,List.append_assoc] using index.initial) (by simpa only [out,reuse_window,List.append_assoc] using index.links)⟩
    · exact oldRef.copy (changed _ _ (.inr (.inl (by decide))) (.inl hit) (.inr (by decide)))
  exact ⟨t,run,⟨full,index,space,after,cache⟩,frame,keys,by omega,changed,references,regs⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex
