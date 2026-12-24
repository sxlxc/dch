module

public import DCH.Merger.Machine.LostEqualityMargins
public import DCH.Merger.Machine.ReplaceSplicePhases

/-! The cache answers both saved line-16 reads for any exposed interior
pivot in the covered horizontal interval of the next source edit. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code BridgeCode LostEquality Historical Set GuardIndex Overlay
open SharedHandle.Creation SharedHandle.Alignment
open scoped Classical

theorem EqualityIndex.Cache.fields {h : Storage} {room : Point→Bool→ℕ} {D : Set Point} {logs : Bool→EqualityIndex.Log}
    (c : ∀ side,EqualityIndex.Cache h D (fun q => room q true) side (logs side))
    (cells_ : Bool→List Cell) (inD : ∀d z,z∈cells_ d → z.point∈D) :
    EqualityFields h room (fun d => EqualityIndex.cacheSlot (logs d)) cells_ :=
  fun d z m g => (c d).read (inD d z m) g

theorem EqualityIndex.Cache.exposed_slots {S V T G} {table : CandidateTable S} {a b : SiteEnd S V G}
    {ss : Sites table a b} {row : EdgeEquality S V G→EqualityIndex.EndRow} {h D room side}
    (c : EqualityIndex.Cache h D room side (EqualityIndex.logOf row ss)) (faces : ∀e,Facing e (row e).pair)
    {loc : SiteEnd S V G→ℕ} (id : ∀e,loc (.equality e)=(row e).addr)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (shown : v.old∈upperVertices (S∪V : Finset Point)) (different : v.old∉S)
    (cuts : ∀k∈G,k.Local (upperClosure S) (upperClosure V)) (bracket : a.toRight.1≤l.1 ∧ r.1≤b.toLeft.1)
    (inside : v.old∈D) (g : Bool) (z : Point) (at_ : Capture.chosen v g=some z) :
    WorkingGuard.Slot g ss loc z.1 (name (cacheSlot (logOf row ss) v.old g)) := by
  have lo := (edit.old_left_link left).2.2.1
  have hi := (edit.old_right_link right).2.2.1
  have lower := (owner_before false a).trans bracket.1
  have upper := bracket.2.trans (neg_le_neg_iff.mp (owner_before true b))
  have span := span_between (endpoint_inner a) (endpoint_inner b) ⟨lower.trans lo.le,hi.le.trans upper⟩
  obtain ⟨inner,above⟩ := exposed_above edit left right shown different span cuts
  cases g
  · obtain rfl := Option.some.inj (left.symm.trans at_)
    exact c.slot faces id inside (edit.old_left_link left) ⟨lower,(lo.trans hi).le.trans upper⟩ inner above
  · obtain rfl := Option.some.inj (right.symm.trans at_)
    exact c.slot faces id inside (edit.old_right_link right) ⟨lower.trans (lo.trans hi).le,upper⟩ inner above

variable {was : Storage} {s : Mem} {I : Inputs} {d : Bool} {pivot : Point} {L : List Point}
  {dir lh rh : ℕ} {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
local notation "S" => List.toFinset (I.side (!d))
local notation "V" => List.toFinset (I.side d)

theorem SplicePost.indexed_slots (post : SplicePost was s I d pivot L dir lh rh A B es xs slots)
    (legal : LegalReplace I d pivot L) {G : Finset Shortcut} {table : CandidateTable S} {a b : SiteEnd S V G}
    (ss : Sites table a b) (row : EdgeEquality S V G→EqualityIndex.EndRow) (loc : SiteEnd S V G→ℕ)
    (faces : ∀e,Facing e (row e).pair) (id : ∀e,loc (.equality e)=(row e).addr)
    {room : Point→Bool→ℕ} (fields : EqualityFields was room slots (fun g => cells g A B))
    (cache : EqualityIndex.Cache was {q | q∈(A++B).map Cell.point} (fun q => room q true) d (EqualityIndex.logOf row ss))
    {l r : Point} (left : post.view.leftEnd=some l) (right : post.view.rightEnd=some r)
    (cuts : ∀k∈G,k.Local (upperClosure S) (upperClosure V)) (bracket : a.toRight.1≤l.1 ∧ r.1≤b.toLeft.1)
    (dis : Disjoint S V) (g : Bool) (z : Point) (chosen : Capture.chosen post.view g=some z) :
    WorkingGuard.Slot g ss loc z.1 (name (slots d pivot g)) := by
  have member := (post.valid.before.inputs post.view.old).mp (by simp [SpliceView.oldList])
  have shown : post.view.old∈upperVertices (S∪V : Finset Point) := by
    simpa only [Finset.union_comm S V,side_union,post.old] using mem_upperChain.mp legal.exposed
  have gm : post.guards.old∈cells d A B := (congrArg (fun cs => post.guards.old∈cs) post.guards.source).mpr (List.mem_append_right _ List.mem_cons_self)
  have own : post.view.old∈(A++B).map Cell.point := by rw [post.old,←post.guards.point];exact List.mem_map_of_mem (by cases d <;> first | exact List.mem_append_left _ gm | exact List.mem_append_right _ gm)
  have selected := cache.exposed_slots faces id post.valid left right shown (fun h => Finset.disjoint_left.mp dis h member) cuts bracket own g z chosen
  have physical := fields d post.guards.old gm g
  rw [post.guards.point,←post.old] at physical
  rw [←post.old]
  exact Option.some.inj ((cache.read own g).symm.trans physical) ▸ selected

end DCH.Merger.Physical.PaperReplace
