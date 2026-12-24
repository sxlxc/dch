module

public import DCH.Merger.Machine.LostEqualityOccurrence

/-! Maintain the marker invariant on the full represented archive. The
incoming and outgoing site windows are indexed by the same phase patch. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open Historical Overlay GuardIndex PointerMachine FingerTree.Code SourceSplice BridgeCode
open scoped Classical
variable {S V T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "Old" => SiteEnd S V G
local notation "New" => SiteEnd S T G

structure MarkedSites (h : Storage) (faces pub : Point→EndRow) (owner : SiteKey→ℕ)
    {a b : Old} (ss : Sites table a b) (root : ℕ) (xs : List SiteRow)
    (P : Set ℕ) (D : Set Point) (loc room : Point→ℕ) (side : Bool) : Prop where
  resident : ResidentSites h faces owner ss root xs P D loc room side
  header : read h root 0=some .nil
  marks : Marks h P pub (ss.records.map ownerKey) xs

private theorem key_slices {a b p q : Old} {ss : Sites table a b} (part : ss.Local p q) :
    ss.records.map ownerKey=part.before.records.map ownerKey++(part.live.records.map ownerKey++part.after.records.map ownerKey) := by
  simpa only [Sites.append_records,List.map_append] using congrArg (fun s => (Sites.records s).map ownerKey) part.same

private theorem Marks.split {h P pub} {ks ls : List SiteKey} {xs ys : List SiteRow}
    (marks : Marks h P pub (ks++ls) (xs++ys)) (len : xs.length=ks.length) : Marks h P pub ks xs ∧ Marks h P pub ls ys := by
  exact ⟨by simpa only [len,List.take_left] using List.forall₂_take_append _ _ _ marks,
    by simpa only [len,List.drop_left] using List.forall₂_drop_append _ _ _ marks⟩

theorem Window.markers {a b p q : Old} {ss : Sites table a b} {part : ss.Local p q}
    {h : Storage} {P} {faces pub : Point→EndRow} {loc room} (w : Window (fun e => faces e.point) part h P loc room)
    (marks : Marks h P pub (ss.records.map ownerKey) (w.before++w.middle++w.after_)) :
    Marks h P pub (part.before.records.map ownerKey) w.before ∧
    Marks h P pub (part.live.records.map ownerKey) w.middle ∧ Marks h P pub (part.after.records.map ownerKey) w.after_ := by
  rw [key_slices part,List.append_assoc] at marks
  obtain ⟨pre,later⟩ := Marks.split marks (by simpa only [List.length_map] using w.first.length_eq)
  exact ⟨pre,Marks.split later (by simpa only [List.length_map] using w.changed.length_eq)⟩

theorem MarkedSites.splice {a b p q : Old} {ss : Sites table a b} {part : ss.Local p q}
    {a' b' : New} {after_ : Sites table a' b'} {n} (patch : ArchivePatch part after_ n)
    {h k : Storage} {P} {faces pub : Point→EndRow} {loc room} (w : Window (fun e => faces e.point) patch.old.localPart h P loc room)
    {first D owner side nextFaces} (prior : MarkedSites h faces pub owner ss first (w.before++w.middle++w.after_) P D loc room side)
    {middle : List SiteRow} (marks : Marks h P pub (patch.window.live.records.map ownerKey) middle)
    (resident : ResidentSites k nextFaces owner after_ first (w.before++middle++w.after_) P D loc room side)
    (frame : ∀i f,(i∉P ∨ f.val<4 ∨ 7<f.val) → f≠1 → f≠8 → read k i f=read h i f) (refs : RefsKept h k) :
    MarkedSites k nextFaces pub owner after_ first (w.before++middle++w.after_) P D loc room side := by
  obtain ⟨pre,_,post⟩ := w.markers prior.marks
  have one : patch.window.before.records.map ownerKey=patch.old.localPart.before.records.map ownerKey := by
    rw [record_owner_keys,record_owner_keys,patch.prefixKeys];rfl
  have two : patch.window.after.records.map ownerKey=patch.old.localPart.after.records.map ownerKey := by
    rw [record_owner_keys,record_owner_keys,patch.suffixKeys];rfl
  have all : Marks h P pub (after_.records.map ownerKey) (w.before++middle++w.after_) := by
    rw [key_slices patch.window,one,two,List.append_assoc]
    exact List.rel_append pre (List.rel_append marks post)
  exact ⟨resident,(frame first 0 (.inr (.inl (by decide))) (by decide) (by decide)).trans prior.header,all.imp (fun _ _ m => m.kept frame refs)⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex
