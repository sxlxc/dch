module

public import DCH.Merger.ReestablishExtension
import Mathlib.Tactic

/-! Dispatch an actual left- or right-open output of the first pass to
the second pass, identifying both its old splitter and its new crossing
from the old and new site lists. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {tab : CandidateTable V}
local notation "Old" => SiteEnd S V G
local notation "E" => EdgeEquality S V G
local notation "Rev" => EdgeEquality V S K
local notation "C" => PointCertificate V S K
local notation "New" => EdgeEquality S T G
local notation "U" => discretize T G
local notation "D" => discretize S K

/-- Streak with its old open boundary on the left, or its reflection.
The only new data supplied to the call are the post-edit arrays and
the fused first-pass output. -/
theorem Sites.extend_fringe_named {a b p q : Old} (sites : Sites table a b) {s : sites.Local p q}
    (prior : Opposite (K:=K) tab sites.bands)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (ld : l.1∈Icc a.point.1 b.point.1) (rd : r.1∈Icc a.point.1 b.point.1)
    (lp : Choice false sites.certs sites.equalities l.1 v.old.1 p) (rq : Choice true sites.certs sites.equalities r.1 v.old.1 q)
    (oldGP : GeneralPosition (S∪V : Finset Point)) (oldDis : Disjoint S V)
    (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (formerCuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (reverseCuts : ∀ h∈K, h.Local (upperClosure V) (upperClosure S))
    (shrunk : upperClosure T⊆upperClosure V) (domains : ∀ x∈Icc p.point.1 q.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    {F : List (SiteBand S T G)} (clean : SiteBand.Fused U p.point.1 q.point.1 F)
    (d : Bool) (x : ℝ) (f : New) (placed : (if d then SiteBand.reversed (.equality f) (.cut x) else .reversed (.cut x) (.equality f))∈F)
    (rows : CandidateTable T) (array : ColumnArray (UpperChain T)) (valid : ∀ x, array.Valid x) :
    ∃ (old : Rev) (shield : C) (saved : OpenAt d tab old shield) (sel : PointCertificate T S K) (crossing : EdgeEquality T S K),
      old.point.1=x ∧ sel.origin=shield.origin ∧ crossing.point=f.point ∧
      .selected shield∈prior.ends ∧ .equality old∈prior.ends ∧ f.point.1∈Ioo l.1 r.1 ∧
      (if d then old.point.1∈Ioo v.old.1 r.1 else old.point.1∈Ioo l.1 v.old.1) ∧
      (if h : d=true then Nonempty (Extended rows array (.equality crossing) (.selected sel) (show Archived tab (.equality old) (.selected shield) from by simpa [OpenAt,h] using saved).cell.energy v.fresh.length)
       else Nonempty (Extended rows array (.selected sel) (.equality crossing) (show Archived tab (.selected shield) (.equality old) from by simpa [OpenAt,h] using saved).cell.energy v.fresh.length)) := by
  have cuts (h : Shortcut) (m : h∈G) := (formerCuts h m).shrink (Subset.rfl : upperClosure S⊆_) shrunk
  have model := RoofSite.on_domains gp dis cuts domains
  have wings := Sites.choice_wings s left right lp rq
  have nearby {u t : ReverseEnd S T G} (mem : SiteBand.reversed u t∈F) :=
    reverse_endpoints clean.tiling edit wings (fun _ h => span_between (endpoint_mem p) (endpoint_mem q) h) left right mem
  have oldlv := (edit.old_left_link left).1
  have oldrv := (edit.old_right_link right).2.1
  have lv := retained_vertex edit oldlv (fun eq => (edit.old_left_link left).2.2.1.ne (congrArg Prod.fst eq))
  have rv := retained_vertex edit oldrv (fun eq => (edit.old_right_link right).2.2.1.ne (congrArg Prod.fst eq.symm))
  cases d with
  | false =>
    change SiteBand.reversed (.cut x) (.equality f)∈F at placed
    obtain ⟨sound,low,width,high⟩ := clean.tiling.restrictions _ placed
    have first : x=p.point.1 := (clean.ends _ placed).1 rfl
    obtain ⟨e,old,shield,same,align,arc,sm,om,⟨saved⟩⟩ := sites.fringe_named prior edit left right false l rfl ld lp (first ▸ sound.1) oldGP oldDis formerCuts reverseCuts
    subst p
    change x=e.point.1 at first
    subst x
    have bounds := nearby placed
    have after := (opposite_avoids f rv (domains _ ⟨low.trans width.le,high⟩).2 gp dis cuts)
    have hit : f.point.1∈Ioo l.1 r.1 := ⟨arc.1.trans width,lt_of_le_of_ne bounds.2 after⟩
    obtain ⟨new_,cross,src,dst,job⟩ := restore_left_open edit left right shield old e align f saved arc hit width oldGP oldDis gp dis cuts reverseCuts shrunk
      (model.restrict low high) sound rows array (valid _) (valid _)
    exact ⟨old,shield,saved,new_,cross,congrArg Prod.fst align,src,dst,sm,om,hit,align ▸ arc,job⟩
  | true =>
    change SiteBand.reversed (.equality f) (.cut x)∈F at placed
    obtain ⟨sound,low,width,high⟩ := clean.tiling.restrictions _ placed
    have stop_ : x=q.point.1 := (clean.ends _ placed).2 rfl
    obtain ⟨e,old,shield,same,align,arc,sm,om,⟨saved⟩⟩ := sites.fringe_named prior edit left right true r rfl rd rq (stop_ ▸ sound.2.1) oldGP oldDis formerCuts reverseCuts
    subst q
    change x=e.point.1 at stop_
    subst x
    have bounds := nearby placed
    have before := opposite_avoids f lv (domains _ ⟨low,width.le.trans high⟩).2 gp dis cuts
    have edge : e.point.1∈Ioo v.old.1 r.1 := ⟨neg_lt_neg_iff.mp arc.2,neg_lt_neg_iff.mp arc.1⟩
    have hit : f.point.1∈Ioo l.1 r.1 := ⟨lt_of_le_of_ne bounds.1 before.symm,width.trans edge.2⟩
    obtain ⟨cross,new_,dst,src,job⟩ := restore_right_open edit left right shield old e align f saved edge hit width oldGP oldDis gp dis cuts reverseCuts shrunk
      (model.restrict low high) sound rows array (valid _) (valid _)
    exact ⟨old,shield,saved,new_,cross,congrArg Prod.fst align,src,dst,sm,om,hit,align ▸ edge,job⟩

theorem Sites.extend_fringe_stored {a b p q : Old} (sites : Sites table a b) {s : sites.Local p q}
    (prior : Opposite (K:=K) tab sites.bands)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (ld : l.1∈Icc a.point.1 b.point.1) (rd : r.1∈Icc a.point.1 b.point.1)
    (lp : Choice false sites.certs sites.equalities l.1 v.old.1 p) (rq : Choice true sites.certs sites.equalities r.1 v.old.1 q)
    (oldGP : GeneralPosition (S∪V : Finset Point)) (oldDis : Disjoint S V)
    (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (formerCuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (reverseCuts : ∀ h∈K, h.Local (upperClosure V) (upperClosure S))
    (shrunk : upperClosure T⊆upperClosure V) (domains : ∀ x∈Icc p.point.1 q.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    {F : List (SiteBand S T G)} (clean : SiteBand.Fused U p.point.1 q.point.1 F)
    (d : Bool) (x : ℝ) (f : New) (placed : (if d then SiteBand.reversed (.equality f) (.cut x) else .reversed (.cut x) (.equality f))∈F)
    (rows : CandidateTable T) (array : ColumnArray (UpperChain T)) (valid : ∀ x, array.Valid x) :
    ∃ (old : Rev) (shield : C) (saved : OpenAt d tab old shield) (sel : PointCertificate T S K) (crossing : EdgeEquality T S K),
      old.point.1=x ∧ sel.origin=shield.origin ∧ crossing.point=f.point ∧
      (if h : d=true then Nonempty (Extended rows array (.equality crossing) (.selected sel) (show Archived tab (.equality old) (.selected shield) from by simpa [OpenAt,h] using saved).cell.energy v.fresh.length)
       else Nonempty (Extended rows array (.selected sel) (.equality crossing) (show Archived tab (.selected shield) (.equality old) from by simpa [OpenAt,h] using saved).cell.energy v.fresh.length)) := by
  obtain ⟨old,shield,saved,sel,cross,x,y,z,_,_,_,_,run⟩ := sites.extend_fringe_named (s:=s) prior edit left right ld rd lp rq
    oldGP oldDis gp dis formerCuts reverseCuts shrunk domains clean d x f placed rows array valid
  exact ⟨old,shield,saved,sel,cross,x,y,z,run⟩

theorem Sites.extend_fringe {a b p q : Old} (sites : Sites table a b) {s : sites.Local p q}
    {w : EdgeWindows V D} {arr last : ColumnArray (UpperChain V)}
    {out : List (List (CertifiedPiece S V G K))} {k : ℕ} (prior : StoredSecond w tab arr sites.bands last out k)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (ld : l.1∈Icc a.point.1 b.point.1) (rd : r.1∈Icc a.point.1 b.point.1)
    (lp : Choice false sites.certs sites.equalities l.1 v.old.1 p) (rq : Choice true sites.certs sites.equalities r.1 v.old.1 q)
    (oldGP : GeneralPosition (S∪V : Finset Point)) (oldDis : Disjoint S V)
    (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (formerCuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (reverseCuts : ∀ h∈K, h.Local (upperClosure V) (upperClosure S))
    (shrunk : upperClosure T⊆upperClosure V) (domains : ∀ x∈Icc p.point.1 q.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    {F : List (SiteBand S T G)} (clean : SiteBand.Fused U p.point.1 q.point.1 F)
    (d : Bool) (x : ℝ) (f : New) (placed : (if d then SiteBand.reversed (.equality f) (.cut x) else .reversed (.cut x) (.equality f))∈F)
    (rows : CandidateTable T) (array : ColumnArray (UpperChain T)) (valid : ∀ x, array.Valid x) :
    ∃ (old : Rev) (shield : C) (saved : OpenAt d tab old shield) (sel : PointCertificate T S K) (crossing : EdgeEquality T S K),
      old.point.1=x ∧ sel.origin=shield.origin ∧ crossing.point=f.point ∧
      (if h : d=true then Nonempty (Extended rows array (.equality crossing) (.selected sel) (show Archived tab (.equality old) (.selected shield) from by simpa [OpenAt,h] using saved).cell.energy v.fresh.length)
       else Nonempty (Extended rows array (.selected sel) (.equality crossing) (show Archived tab (.selected shield) (.equality old) from by simpa [OpenAt,h] using saved).cell.energy v.fresh.length)) := by
  exact sites.extend_fringe_stored (s:=s) prior.opposite.some edit left right ld rd lp rq oldGP oldDis gp dis formerCuts reverseCuts shrunk domains clean d x f placed rows array valid

end DCH.Merger.Historical
