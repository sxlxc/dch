module
public import DCH.Unified.Merger.PhysMergerFinal.CrossingWire.Tape

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.CrossingWire
open PointerMachine HeapFrame DCH.Unified.JoinDelete DisjointCore DisjointCoreBack
open TieBookWrapper (Heap Row Split)
open GuardWindowBridge.Schedule
open scoped Classical

structure Item where
  event : Event
  edges : Edges
  base : ℕ
  before : Word

def Item.site (p : Item) := p.edges.site p.base
def Item.box (p : Item) := (p.event.query.sep,wiredRow p.edges.divider p.site.addr .nil)
def Item.header (p : Item) := (p.site.addr,siteRow p.site p.before .nil)
def Item.body (p : Item) := (p.edges.rows p.base p.before .nil).take 4
def Item.addrs (p : Item) := (p.edges.rows p.base p.before .nil).map Prod.fst

def boxTape (ps : List Item) := ps.map Item.box
def sideTape (ps : List Item) (b : Bool) := (ps.filter fun p => p.site.polarity == b).map Item.header
def boxIds (ps : List Item) := (boxTape ps).map Prod.fst
def sideIds (ps : List Item) (b : Bool) := (sideTape ps b).map Prod.fst

theorem side_mem {ps : List Item} {b : Bool} {i : ℕ} (m : i ∈ sideIds ps b) :
    i ∈ ps.flatMap Item.addrs := by
  obtain ⟨r,m,eq⟩ := List.mem_map.mp m
  unfold sideTape at m
  obtain ⟨p,m,eq'⟩ := List.mem_map.mp m
  rw [← eq,← eq']
  exact List.mem_flatMap.mpr ⟨p,(List.mem_filter.mp m).1,by simp [Item.addrs,Item.header,Item.site,Edges.rows,Edges.site]⟩

theorem side_nodup {ps : List Item} (nd : (ps.flatMap Item.addrs).Nodup) (b : Bool) :
    (sideIds ps b).Nodup := by
  apply List.Nodup.sublist _ nd
  clear nd
  induction ps with
  | nil => exact .slnil
  | cons p ps ih =>
    by_cases eq : p.site.polarity = b
    · simp only [sideIds,sideTape,List.filter_cons,beq_iff_eq,eq,↓reduceIte,List.map_cons,
        List.flatMap_cons,Item.addrs,Edges.rows,List.map_nil,List.map_cons,List.nil_append,List.cons_append]
      exact List.Sublist.cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ ih))))
    · have sub : (ps.flatMap Item.addrs).Sublist ((p::ps).flatMap Item.addrs) :=
        List.sublist_append_right _ _
      simpa [sideIds,sideTape,eq] using ih.trans sub

theorem side_append (ps : List Item) (p : Item) (b : Bool) :
    sideTape (ps++[p]) b = sideTape ps b ++ (if p.site.polarity = b then [p.header] else []) := by
  by_cases h : p.site.polarity = b <;> simp [sideTape,h]

theorem sideIds_append (ps : List Item) (p : Item) (b : Bool) :
    sideIds (ps++[p]) b = sideIds ps b ++ (if p.site.polarity = b then [p.site.addr] else []) := by
  unfold sideIds
  rw [side_append,List.map_append]
  split <;> rfl

theorem item_disjoint {ps : List Item} (nd : (ps.flatMap Item.addrs).Nodup)
    {u v : Item} (mu : u ∈ ps) (mv : v ∈ ps) {j : ℕ}
    (uj : j ∈ u.addrs) (vj : j ∈ v.addrs) : u = v := by
  induction ps with
  | nil => contradiction
  | cons w ws ih =>
    obtain ⟨_,n,off⟩ := List.nodup_append.mp (show (w.addrs ++ ws.flatMap Item.addrs).Nodup from nd)
    have a := List.mem_cons.mp mu
    have b := List.mem_cons.mp mv
    rcases a with rfl|hu <;> rcases b with rfl|hv
    · rfl
    · exact (off j uj j (List.mem_flatMap.mpr ⟨_,hv,vj⟩) rfl).elim
    · exact (off j vj j (List.mem_flatMap.mpr ⟨_,hu,uj⟩) rfl).elim
    exact ih n hu hv

theorem header_mem (p : Item) : p.header.1 ∈ p.addrs := by
  simp [Item.header,Item.addrs,Item.site,Edges.rows,Edges.site]

theorem body_not_header {ps : List Item} (nd : (ps.flatMap Item.addrs).Nodup)
    {u v : Item} (mu : u ∈ ps) (mv : v ∈ ps) {r : ℕ × Row} (mr : r ∈ u.body) :
    r.1 ≠ v.header.1 := by
  intro eq
  have body : r.1 ∈ u.addrs := List.mem_map_of_mem (List.mem_of_mem_take mr)
  obtain rfl := item_disjoint nd mu mv body (eq.symm ▸ header_mem v)
  have k := List.mem_map_of_mem (f:=Prod.fst) mr
  simp only [Item.body,Edges.rows,List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,
    List.mem_cons,List.not_mem_nil,or_false] at k
  change r.1 = u.base+4 at eq
  omega

structure Inventory (s : WireStore) (d c f : Heap) (ps : List Item) : Prop where
  split : Split s.heap c (d ∪ f)
  disjoint : d.Disjoint f
  allocated : c.keys = (ps.flatMap Item.addrs).toFinset
  unique : (ps.flatMap Item.addrs).Nodup
  boxUnique : (boxIds ps).Nodup
  boxRows : Tape d 6 (boxTape ps)
  siteRows : ∀ b, Tape c 1 (sideTape ps b)
  bodyRows : ∀ p ∈ ps, ∀ r ∈ p.body, c.lookup r.1 = some r.2
  boxHead : s.reg 1 = front (boxIds ps)
  boxTail : s.reg 2 = optPtr (boxIds ps).getLast?
  siteHead : ∀ b, s.reg (siteHeadReg b) = front (sideIds ps b)
  siteTail : ∀ b, s.reg (siteTailReg b) = optPtr (sideIds ps b).getLast?
  nil : s.reg 8 = .nil

theorem Inventory.init {ev : Word} {d f : Heap} (df : d.Disjoint f) :
    Inventory (wireArgs ev (d ∪ f)) d ∅ f [] := by
  refine ⟨⟨Finmap.empty_union.symm,TieBookWrapper.emptySep _⟩,df,by simp,
    .nil,.nil,trivial,fun _ => trivial,by simp,rfl,rfl,?_,?_,rfl⟩
  all_goals intro b; cases b <;> rfl

end DCH.Unified.Merger.PhysMergerFinal.CrossingWire
