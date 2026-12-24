module
public import DCH.Unified.Merger.PhysMergerFinal.CrossingWire.Jobs

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.CrossingWire
open PointerMachine HeapFrame DCH.Unified.JoinDelete DisjointCore DisjointCoreBack
open TieBookWrapper (Heap Row Split)
open DisjointCoreCreate.Archive (top firstId)
open DisjointCoreCreate.Incident (Read)
open scoped Classical

def sideSites (ps : List Item) (b : Bool) :=
  (ps.filter fun p => p.site.polarity == b).map Item.site

theorem sideSites_ids (ps : List Item) (b : Bool) :
    (sideSites ps b).map SiteData.addr = sideIds ps b := by
  simp [sideSites,sideIds,sideTape,Item.header,List.map_map,Function.comp_def]

theorem sideSites_top (ps : List Item) (b : Bool) :
    top (sideSites ps b) = front (sideIds ps b) := by
  rw [top,firstId,sideSites_ids]
  rfl

theorem Inventory.descriptors {s : WireStore} {d c f : Heap} {ps : List Item}
    (a : Inventory s d c f ps) {p : Item} (m : p ∈ ps) :
    (∀ b : Bool, c.lookup (p.site.endAt b).addr = some (boundRow (p.site.endAt b))) ∧
    ∀ b : Bool, ∀ l ∈ (p.site.endAt b).line, c.lookup l.addr = some (lineRow l) := by
  constructor
  · intro b
    exact a.bodyRows p m ((p.site.endAt b).addr,boundRow (p.site.endAt b))
      (by cases b <;> simp [Item.body,Item.site,SiteData.endAt,Edges.rows,Edges.site])
  intro b l ml
  have member : (l.addr,lineRow l) ∈ p.body := by
    cases b <;> by_cases e : p.edges.east = true <;>
      simp [Item.site,Edges.site,SiteData.endAt,e] at ml <;> subst l
    all_goals simp [Item.body,Edges.rows]
  exact a.bodyRows p m (l.addr,lineRow l) member

theorem Inventory.reindex {s : WireStore} {d c f : Heap} {ps : List Item}
    (a : Inventory s d c f ps) (b : Bool) :
    Reindex.Path s.heap (sideSites ps b) [] := by
  have rows : ∀ p ∈ ps, ∀ high : Bool,
      s.heap.lookup (p.site.endAt high).addr = some (boundRow (p.site.endAt high)) :=
    fun _ m high => a.split.read ((a.descriptors m).1 high)
  let ss := ps.filter fun p => p.site.polarity == b
  have tape : Tape c 1 (ss.map Item.header) := a.siteRows b
  have mem : ss ⊆ ps := fun _ m => (List.mem_filter.mp m).1
  change Reindex.Path s.heap (ss.map Item.site) []
  clear_value ss
  induction ss with
  | nil => exact .nil _
  | cons p tail ih =>
    have lk := a.split.read tape.1
    have header : s.heap.lookup p.site.addr = some
        (siteRow p.site p.before (top (tail.map Item.site))) := by
      refine lk.trans (congrArg some ?_)
      have eq : (tail.map Item.header).map Prod.fst = (tail.map Item.site).map SiteData.addr := by
        simp [List.map_map,Function.comp_def,Item.header]
      rw [eq]
      funext i; fin_cases i <;> rfl
    have one (high : Bool) : Reindex.origin s.heap p.site high [] ∧ Reindex.Facing s.heap p.site high [] := by
      have rd := rows _ (mem List.mem_cons_self) high
      have h : Read s.heap p.site.addr (if high then 3 else 2) (.ptr (p.site.endAt high).addr) :=
        ⟨_,header,by cases high <;> rfl⟩
      have code : Read s.heap (p.site.endAt high).addr 0 (.scalar (p.site.endAt high).kind.code) :=
        ⟨_,rd,rfl⟩
      have kind : (p.site.endAt high).kind = .equality := by cases high <;> rfl
      exact ⟨⟨h,code,by simp [kind]⟩,h,code,by simp [kind]⟩
    have write (high : Bool) : Reindex.Writes s.heap p.site high [] :=
      ⟨[],[],rfl,(one high).1,(one high).2⟩
    exact Reindex.Path.cons (write false) (write true) ⟨_,header,rfl⟩
      (ih tape.2 (fun _ m => mem (.tail _ m)))

end DCH.Unified.Merger.PhysMergerFinal.CrossingWire
