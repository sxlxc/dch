module

public import DCH.Merger.Machine.LostEqualityMargins

/-! Cache maintenance restricted to the old and new historical windows.
The untouched rows may remain linked to a non-null suffix. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice BridgeCode LostEquality Historical Set GuardIndex Overlay
open scoped Classical

variable {S V : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "E" => EdgeEquality S V G
local notation "End" => SiteEnd S V G

structure Window (row : E→EndRow) {a b p q : End} {ss : Sites table a b} (part : ss.Local p q)
    (h : Storage) (P : Set ℕ) (loc room : Point→ℕ) where
  before : List SiteRow
  middle : List SiteRow
  after_ : List SiteRow
  first : SiteImage row part.before before
  changed : SiteImage row part.live middle
  last : SiteImage row part.after after_
  links : Segment h (rowHead after_) middle
  private_ : ∀v∈middle,v.Private P ∧ contents h loc room v

variable {row : EdgeEquality S V G→EndRow} {a b p q : SiteEnd S V G} {ss : Sites table a b} {part : ss.Local p q}
variable {h : Storage} {P : Set ℕ} {loc room : Point→ℕ}

theorem Window.of_stream_split (part : ss.Local p q) {xs : List SiteRow} (img : SiteImage row ss xs)
    (recs : Stream h xs) (nd : (xs.map SiteRow.addr).Nodup) (private_ : ∀v∈xs,v.Private P ∧ contents h loc room v) :
    ∃ w : Window row part h P loc room,xs=w.before++w.middle++w.after_ := by
  have full : SiteImage row (part.before.append (part.live.append part.after)) xs := part.same ▸ img
  obtain ⟨pre,rest,rfl,hpre,hr⟩ := full.split ..
  obtain ⟨mid,post,rfl,hm,hp⟩ := hr.split ..
  exact ⟨⟨pre,mid,post,hpre,hm,hp,segment_of_stream h pre mid post (by simpa only [List.append_assoc] using recs)
    (by simpa only [List.append_assoc] using nd),fun v m => private_ v (List.mem_append_right _ (List.mem_append_left _ m))⟩,by simp [List.append_assoc]⟩

theorem Window.of_stream (part : ss.Local p q) {xs : List SiteRow} (img : SiteImage row ss xs)
    (recs : Stream h xs) (nd : (xs.map SiteRow.addr).Nodup) (private_ : ∀v∈xs,v.Private P ∧ contents h loc room v) :
    Nonempty (Window row part h P loc room) := by
  obtain ⟨w,_⟩ := Window.of_stream_split part img recs nd private_
  exact ⟨w⟩

def Window.outside (w : Window row part h P loc room) : Log := w.before.flatMap siteLog++w.after_.flatMap siteLog

theorem Window.framed (w : Window row part h P loc room) {k : Storage} (fr : Frame P h k) (public_ : ∀q,loc q∉P) :
    ∃v : Window row part k P loc room,v.before=w.before ∧ v.middle=w.middle ∧ v.after_=w.after_ :=
  ⟨⟨w.before,w.middle,w.after_,w.first,w.changed,w.last,w.links.framed fr (fun z mz => (w.private_ z mz).1),
      fun z mz => ⟨(w.private_ z mz).1,fun a b ab e me pair m =>
        ⟨fr.route (public_ _) ((w.private_ z mz).2 a b ab e me pair m).1,
         fr.route (public_ _) ((w.private_ z mz).2 a b ab e me pair m).2⟩⟩⟩,rfl,rfl,rfl⟩

theorem writer_mem (faces : ∀e,Facing e (row e).pair) {v} (m : v∈rows (fun e => (row e).pair) ss) : v.pivot∈V := by
  obtain ⟨z,edge,_⟩ := row_neighbor _ faces ss m
  cases dir : v.right
  · exact upperVertices_subset _ (show Adjacent (upperVertices V) z v.pivot by simpa [nextTo,dir] using edge).2.1
  · exact upperVertices_subset _ (show Adjacent (upperVertices V) v.pivot z by simpa [nextTo,dir] using edge).1

theorem log_support (faces : ∀e,Facing e (row e).pair) {u} (m : u∈logOf row ss) : u.1.1∈V := by
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
  exact writer_mem faces mv

variable {s : Mem} {side : Bool} {D : Set Point}

theorem Window.update_run (w : Window row part s.heap P loc room) (retire : Bool)
    (cols : ∀e,(row e).column=e.point.1) (faces : ∀e,Facing e (row e).pair)
    (live : ∀p∈D,room p∈s.heap.keys) (unique : ∀x∈V,∀y∈D,room x=room y → x=y)
    (private_ : ∀q,room q∈P) (public_ : ∀q,loc q∉P)
    (cache : Cache s.heap D room side (if retire then logOf row ss else w.outside))
    (cur : s.reg 52=headTo (rowHead w.after_) w.middle) (nil_ : s.reg 44=.nil)
    (zero : s.reg 54=.scalar 0) (end_ : s.reg 55=rowHead w.after_) :
    ∃t,(windowSweep side retire).Runs s t (63*part.live.records.length+4) s.size ∧ Frame P s.heap t.heap ∧
      Cache t.heap D room side (if retire then w.outside else logOf row ss) ∧
      t.heap=patch room side retire w.middle s.heap ∧ ∀i,preserved i → t.reg i=s.reg i := by
  obtain ⟨t,run,heap,fr,regs⟩ := window_runs s side retire w.middle (rowHead w.after_) P loc room w.links
    private_ public_ w.private_ cur nil_ zero end_
  refine ⟨t,w.changed.length_eq ▸ run,fr,?_,heap,regs⟩
  have act := w.changed.effect cols faces s.heap D room side retire live (fun p mp v mv => unique _ (writer_mem faces mv) _ mp)
  have ext_ : wings (row:=row) part=w.outside := exterior_physical cols part w.first w.last
  rw [heap]
  cases retire
  · exact act.install (ext_ ▸ cache) (log_union row part) (log_apart row faces part)
  · exact ext_ ▸ act.retire cache (log_union row part) (log_apart row faces part)

end DCH.Merger.Physical.PaperReplace.EqualityIndex
