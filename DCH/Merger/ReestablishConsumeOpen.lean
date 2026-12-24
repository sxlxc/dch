module

public import DCH.Merger.ReestablishExtendedLog
import Mathlib.Tactic

/-! Consume either one-sided crossing of the fused slab using the archived
opening and one pass over the fresh packet. The temporary rank array is
used only to identify the framed slice in the correctness proof. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex OracleArray TreeSplitter
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {tab : CandidateTable V}
local notation "Old" => SiteEnd S V G
local notation "C" => PointCertificate V S K
local notation "Rev" => EdgeEquality V S K
local notation "E" => EdgeEquality S T G
local notation "New" => PointCertificate T S K
local notation "Cross" => EdgeEquality T S K
local notation "End" => SiteEnd T S K
local notation "U" => discretize T G
local notation "D" => discretize S K

def OpenAt.rows {e : Rev} {s : C} (d : Bool) : OpenAt d tab e s → Slice (SiteInput V) := by
  cases d <;> exact fun a => a.saved.rows

def openStart (d : Bool) (s : New) (e : Cross) : End := if d then .equality e else .selected s

def openStop (d : Bool) (s : New) (e : Cross) : End := if d then .selected s else .equality e

theorem store_extension {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T) (oldCuts : ∀ h∈K, h.Local (upperClosure V) (upperClosure S))
    (shrunk : upperClosure T⊆upperClosure V) (newTable : CandidateTable T) (arr : ColumnArray (UpperChain T)) (valid : ∀ x, arr.Valid x)
    (d : Bool) (old : Rev) (shield : C) (saved : OpenAt d tab old shield) (s : New) (c : Cross) (f : E)
    (ss : s.origin=shield.origin) (cf : c.point=f.point) (hit : f.point.1∈Ioo l.1 r.1)
    (arc : if d then old.point.1∈Ioo v.old.1 r.1 else old.point.1∈Ioo l.1 v.old.1)
    (run : Nonempty (Extended newTable arr (openStart d s c) (openStop d s c) (sliceCredit (OpenAt.rows d saved)) v.fresh.length)) :
      let prev := OpenAt.rows d saved
      let start := openStart d s c
      let stop := openStop d s c
      let full := v.extensionSlice d newTable prev.first prev.past c.point.1
      ∃ log : OpenLog newTable start stop full, v.fresh.length+log.work+log.ready.energy+(log.events.map (PhaseEvent.work (sharpWindows T D))).sum ≤
        sliceCredit prev+8*v.fresh.length+2+37*(PhaseEvent.selections log.events).card+2*closedColumns (UpperChain D) start.toRight.1 stop.toLeft.1 := by
  have former := Finset.union_comm S T ▸ gp
  have cuts (k : Shortcut) (m : k∈K) := (oldCuts k m).shrink shrunk (Subset.rfl : upperClosure S⊆_)
  have inside : InnerSpan (UpperChain S) c.point.1 := cf ▸ f.span_pair f ⟨le_rfl,le_rfl⟩
  cases d with
  | false =>
    change old.point.1∈Ioo l.1 v.old.1 at arc
    change Archived tab (.selected shield) (.equality old) at saved
    have pre : shield.origin.1<old.point.1 := saved.valid.2.1.1
    have anchor := edit.left_target_covers left shield.rays.vertex (pre.trans arc.2)
    have width : s.origin.1≤c.point.1 := ss ▸ cf ▸ (anchor.trans hit.1.le)
    have model := model_between former dis.symm cuts s.rays.vertex.1 c.inner (selected_span s) inside
    have rows := newTable.interval_correct arr s.origin c.point width (valid _) (valid _)
    have frame := CandidateFrame.start newTable arr s.origin c.point width (valid _) (valid _)
    have frame' : CandidateFrame newTable shield.origin c.point (newTable.interval arr shield.origin c.point).handle := by simpa only [ss] using frame
    have rows' : SliceRows shield.origin c.point (newTable.interval arr shield.origin c.point).handle := by simpa only [ss] using rows
    have desc := CandidateTable.extend_left_frame (p:=shield.origin) (e:=old.point) edit left right saved.frame saved.valid.1 shield.rays.vertex anchor arc (cf ▸ hit) pre.le frame' rows'
    rw [←ss] at desc
    obtain ⟨out⟩ := run
    obtain ⟨log,charge⟩ := out.store_at desc model
    exact ⟨log,by change v.fresh.length+log.work+log.ready.energy+_ ≤ sliceCredit saved.saved.rows+8*v.fresh.length+2+37*_+2*_; change _ ≤ sliceCredit saved.saved.rows+7*v.fresh.length+2+37*_+2*_ at charge; omega⟩
  | true =>
    change old.point.1∈Ioo v.old.1 r.1 at arc
    change Archived tab (.equality old) (.selected shield) at saved
    have post : old.point.1<shield.origin.1 := saved.valid.2.1.1
    have anchor := edit.right_target_covers right shield.rays.vertex (arc.1.trans post)
    have width : c.point.1≤s.origin.1 := ss ▸ cf ▸ (hit.2.le.trans anchor)
    have model := model_between former dis.symm cuts c.inner s.rays.vertex.1 inside (selected_span s)
    have rows := newTable.interval_correct arr c.point s.origin width (valid _) (valid _)
    have frame := CandidateFrame.start newTable arr c.point s.origin width (valid _) (valid _)
    have frame' : CandidateFrame newTable c.point shield.origin (newTable.interval arr c.point shield.origin).handle := by simpa only [ss] using frame
    have rows' : SliceRows c.point shield.origin (newTable.interval arr c.point shield.origin).handle := by simpa only [ss] using rows
    have desc := CandidateTable.extend_right_frame (q:=shield.origin) (e:=old.point) edit left right saved.frame saved.valid.1 shield.rays.vertex anchor arc (cf ▸ hit) post.le frame' rows'
    rw [←ss] at desc
    obtain ⟨out⟩ := run
    obtain ⟨log,charge⟩ := out.store_at desc model
    exact ⟨log,by change v.fresh.length+log.work+log.ready.energy+_ ≤ sliceCredit saved.saved.rows+8*v.fresh.length+2+37*_+2*_; change _ ≤ sliceCredit saved.saved.rows+7*v.fresh.length+2+37*_+2*_ at charge; omega⟩

theorem Sites.consume_open {a b p q : Old} {sites : Sites table a b} (part : sites.Local p q)
    (prior : Opposite (K:=K) tab sites.bands) {v : SpliceView} (edit : v.Valid V T) {l r : Point}
    (left : v.leftEnd=some l) (right : v.rightEnd=some r) (ld : l.1∈Icc a.point.1 b.point.1) (rd : r.1∈Icc a.point.1 b.point.1)
    (lp : Choice false sites.certs sites.equalities l.1 v.old.1 p) (rq : Choice true sites.certs sites.equalities r.1 v.old.1 q)
    (oldGP : GeneralPosition (S∪V : Finset Point)) (oldDis : Disjoint S V) (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (formerCuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (oldCuts : ∀ h∈K, h.Local (upperClosure V) (upperClosure S))
    (shrunk : upperClosure T⊆upperClosure V) (domains : ∀ x∈Icc p.point.1 q.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    {F : List (SiteBand S T G)} (clean : SiteBand.Fused U p.point.1 q.point.1 F)
    (d : Bool) (x : ℝ) (f : E) (placed : (if d then SiteBand.reversed (.equality f) (.cut x) else .reversed (.cut x) (.equality f))∈F)
    (newTable : CandidateTable T) :
    ∃ (old : Rev) (shield : C) (saved : OpenAt d tab old shield) (s : New) (c : Cross),
      old.point.1=x ∧ s.origin=shield.origin ∧ c.point=f.point ∧ .selected shield∈prior.ends ∧ .equality old∈prior.ends ∧
      f.point.1∈Ioo l.1 r.1 ∧ (if d then old.point.1∈Ioo v.old.1 r.1 else old.point.1∈Ioo l.1 v.old.1) ∧
      let prev := OpenAt.rows d saved
      let start := openStart d s c
      let stop := openStop d s c
      let full := v.extensionSlice d newTable prev.first prev.past c.point.1
      ∃ log : OpenLog newTable start stop full, v.fresh.length+log.work+log.ready.energy+(log.events.map (PhaseEvent.work (sharpWindows T D))).sum ≤
        sliceCredit prev+8*v.fresh.length+2+37*(PhaseEvent.selections log.events).card+2*closedColumns (UpperChain D) start.toRight.1 stop.toLeft.1 := by
  let arr := ColumnArray.build (UpperChain T) (upperChain_increasing T)
  have valid (x : ℝ) : arr.Valid x := ColumnArray.valid_build _ _
  obtain ⟨old,shield,saved,s,c,ex,ss,cf,sm,em,hit,arc,run⟩ := sites.extend_fringe_named (s:=part) prior edit left right ld rd lp rq oldGP oldDis gp dis formerCuts oldCuts shrunk domains clean d x f placed newTable arr valid
  refine ⟨old,shield,saved,s,c,ex,ss,cf,sm,em,hit,arc,?_⟩
  exact store_extension edit left right gp dis oldCuts shrunk newTable arr valid d old shield saved s c f ss cf hit arc (by cases d <;> exact run)

end DCH.Merger.Historical
