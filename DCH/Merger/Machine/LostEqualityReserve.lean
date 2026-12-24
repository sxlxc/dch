module

public import DCH.Merger.Machine.LostEqualityBuildWindow

/-! Transport the old archive through site allocations. In particular,
the stop pointer remains live and the new rows cannot coincide with
the header, either untouched wing, or any of the old site cells. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open scoped Classical
variable {h k : Storage} {P : Set ℕ} {pub : Point→EndRow} {owner : SiteKey→ℕ}
  {ds : List Draft} {d : Draft} {xs : List SiteRow} {rs : Stamps} {stop : Word}

variable {ids : List ℕ} {loc room : Point→ℕ}

theorem site_read (al : Allocated h k ids) {j} (live : j∈h.keys) (f) : read k j f=read h j f := by
  obtain ⟨r,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp live)
  simp [FingerTree.Code.read,al.lookup lk,lk]

theorem Routing.allocated (al : Allocated h k ids) {c} (old : Routing h loc room c) :
    Routing k loc room c := by
  obtain ⟨row,lk,x,y⟩ := old.payload.2
  exact ⟨⟨allocated_read al old.payload.1,row,al.lookup lk,x,y⟩,allocated_read al old.backlink,
    allocated_read al old.target,base_live al old.live⟩

theorem contents_allocated (al : Allocated h k ids) {v} (old : contents h loc room v) :
    contents k loc room v := by
  intro a b eq e m pair mp
  obtain ⟨one,two⟩ := old a b eq e m pair mp
  exact ⟨Routing.allocated al one,Routing.allocated al two⟩

theorem Stream.live (st : Stream h xs) {j} (m : j∈xs.map SiteRow.addr) : j∈h.keys := by
  induction xs with
  | nil => cases m
  | cons v vs ih =>
    rcases List.mem_cons.mp m with rfl|ms
    · exact Retained.read_live st.1.1
    · exact ih st.2 ms

theorem Stream.allocated (al : Allocated h k ids) (st : Stream h xs) : Stream k xs := by
  induction xs with
  | nil => trivial
  | cons v vs ih => exact ⟨SiteRow.allocated al st.1,ih st.2⟩

theorem Stream.stop_live {us vs : List SiteRow} (st : Stream h (us++vs)) : Readable (rowHead vs) h := by
  cases vs with
  | nil => exact .inl rfl
  | cons a as_ =>
    exact .inr ⟨a.addr,rfl,st.live (List.mem_map_of_mem (f:=SiteRow.addr) (List.mem_append_right _ List.mem_cons_self))⟩

variable {S T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "End" => SiteEnd S T G

variable {a b p q : SiteEnd S T G} {ss : Sites table a b} {part : ss.Local p q}
  {root : ℕ} {faces : Point→EndRow} {D : Set Point} {side : Bool}

def Window.lift (w : Window (fun e => faces e.point) part h P loc room) (al : Allocated h k ids) :
    Window (fun e => faces e.point) part k P loc room :=
  ⟨w.before,w.middle,w.after_,w.first,w.changed,w.last,w.links.allocated al,
    fun v m => ⟨(w.private_ v m).1,contents_allocated al (w.private_ v m).2⟩⟩

theorem Keys.allocated (al : Allocated h k ids) {as_ bs} (old : Keys h as_ bs) : Keys k as_ bs := by
  induction old with
  | nil => exact .nil
  | cons link _ ih => exact .cons (allocated_read al link) ih

theorem MarkedSites.allocated (al : Allocated h k ids)
    (old : MarkedSites h faces pub owner ss root xs P D loc room side) :
    MarkedSites k faces pub owner ss root xs P D loc room side := by
  let r := old.resident
  refine ⟨⟨r.image,⟨Keys.allocated al r.directory.names,allocated_read al r.directory.initial,
    Stream.allocated al r.directory.links⟩,r.unique,
    fun v m => ⟨(r.data v m).1,contents_allocated al (r.data v m).2⟩,?_⟩,
    allocated_read al old.header,Marks.allocated al old.marks⟩
  exact fun q m g => ⟨fun i hit => allocated_read al ((r.incidence q m g).1 i hit),
    fun no => allocated_read al ((r.incidence q m g).2 no)⟩

private theorem insert_nodup {left old right fresh : List ℕ} (full : (left++old++right).Nodup)
    (new_ : fresh.Nodup) (off : ∀i∈fresh,i∉left++old++right) : (left++fresh++right).Nodup := by
  simp only [List.nodup_append] at full ⊢
  exact ⟨⟨full.1.1,new_,fun _ a _ m eq => off _ m (List.mem_append_left _ (List.mem_append_left _ (eq ▸ a)))⟩,
    full.2.1,fun _ m _ b eq => (List.mem_append.mp m).elim
      (fun u => full.2.2 _ (List.mem_append_left _ u) _ b eq) (fun u => off _ u (List.mem_append_right _ (eq.symm ▸ b)))⟩

theorem MarkedSites.fresh {before middle after_ : List SiteRow}
    (old : MarkedSites h faces pub owner ss root (before++middle++after_) P D loc room side)
    (al : Allocated h k (xs.map SiteRow.addr)) :
    (root::(before++xs++after_).map SiteRow.addr).Nodup := by
  have fresh : ∀j∈xs.map SiteRow.addr,j∉root::(before++middle++after_).map SiteRow.addr := by
    intro j m hit
    rcases List.mem_cons.mp hit with rfl|hit
    · exact separate_nodes al _ m (Retained.read_live old.header)
    · exact separate_nodes al _ m (old.resident.directory.links.live hit)
  have prior := old.resident.unique
  simp only [List.map_append] at prior fresh ⊢
  exact insert_nodup (left:=root::before.map SiteRow.addr) (old:=middle.map SiteRow.addr) prior al.nodup fresh

end DCH.Merger.Physical.PaperReplace.EqualityIndex
