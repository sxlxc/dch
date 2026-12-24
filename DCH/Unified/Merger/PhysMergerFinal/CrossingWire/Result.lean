module
public import DCH.Unified.Merger.PhysMergerFinal.CrossingWire.Loop

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.CrossingWire
open PointerMachine HeapFrame DCH.Unified.JoinDelete DisjointCore DisjointCoreBack
open TieBookWrapper (Heap Row Split)
open GuardWindowBridge.Schedule
open scoped Classical

def Item.job (p : Item) (l r : Loc) (west east : Arc) (after_ : Word) : Job :=
  ⟨p.event.query.sep,p.site,p.before,after_,l,r,p.edges.source,p.edges.target,west,east⟩

def Item.dividerFields (p : Item) (tail : Word) :=
  wiredRow p.edges.divider p.site.addr tail

theorem Tape.rows {h : Heap} {f : Fin 10} {rs : List (ℕ × Row)} (a : Tape h f rs) :
    ∀ r ∈ rs, ∃ w, h.lookup r.1 = some (Function.update r.2 f w) := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    intro u m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,a.1⟩
    exact ih a.2 _ m

theorem Inventory.divider {s : WireStore} {d c f : Heap} {ps : List Item}
    (a : Inventory s d c f ps) (p : Item) (m : p ∈ ps) :
    ∃ w, d.lookup p.event.query.sep = some (p.dividerFields w) := by
  obtain ⟨w,lk⟩ := a.boxRows.rows p.box (List.mem_map_of_mem m)
  exact ⟨w,by simpa [Item.box,Item.dividerFields,wiredRow,Function.update_idem] using lk⟩

theorem Inventory.header {s : WireStore} {d c f : Heap} {ps : List Item}
    (a : Inventory s d c f ps) (p : Item) (m : p ∈ ps) :
    ∃ w, c.lookup p.site.addr = some (siteRow p.site p.before w) := by
  have mem : p.header ∈ sideTape ps p.site.polarity :=
    List.mem_map_of_mem (List.mem_filter.mpr ⟨m,by simp⟩)
  obtain ⟨w,lk⟩ := (a.siteRows _).rows _ mem
  refine ⟨w,lk.trans (congrArg some ?_)⟩
  funext i
  fin_cases i <;> rfl

theorem addrs_count (ps : List Item) : (ps.flatMap Item.addrs).length = 5*ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [Item.addrs,Edges.rows,ih,Nat.mul_succ]

theorem strip_cover {d f : Heap} {jobs : List Job} (sep : d.Disjoint f)
    (keys : d.keys = (jobs.map Job.box).toFinset) (nd : (jobs.map Job.box).Nodup) :
    strip (d ∪ f) jobs = f := by
  induction jobs generalizing d with
  | nil =>
    have empty : d = ∅ := by
      apply Finmap.ext_lookup
      intro i
      apply Finmap.lookup_eq_none.mpr
      rw [← Finmap.mem_keys,keys]
      simp
    simp [strip,empty]
  | cons j js ih =>
    have live : j.box ∈ d := by rw [← Finmap.mem_keys,keys]; simp
    have n := List.nodup_cons.mp nd
    have tail : (d.erase j.box).keys = (js.map Job.box).toFinset := by
      rw [Finmap.keys_erase,keys,List.map_cons,List.toFinset_cons,Finset.erase_insert]
      simpa using n.1
    change strip ((d ∪ f).erase j.box) js = f
    rw [rows_erase_union (fun m => sep _ live m)]
    exact ih (rows_disjoint_erase_left sep) tail n.2

end DCH.Unified.Merger.PhysMergerFinal.CrossingWire
