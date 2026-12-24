module
public import DCH.Unified.Merger.PhysMergerFinal.CrossingWire.Registers

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.CrossingWire
open PointerMachine HeapFrame DCH.Unified.JoinDelete DisjointCore DisjointCoreBack
open TieBookWrapper (Heap Row Split)
open GuardWindowBridge.Schedule
open scoped Classical

def publishBoxes (d : Heap) (ps : List Item) (p : Item) :=
  updField (updField d (some p.event.query.sep) 5 (.ptr p.site.addr))
    (boxIds ps).getLast? 6 (.ptr p.event.query.sep)

def publishSites (c : Heap) (ps : List Item) (p : Item) :=
  updField (insertRows c (p.edges.rows p.base p.before .nil))
    (sideIds ps p.site.polarity).getLast? 1 (.ptr p.site.addr)

theorem boxes_keys (d : Heap) (ps : List Item) (p : Item) :
    (publishBoxes d ps p).keys = d.keys := by simp [publishBoxes]

theorem boxes_rows {d : Heap} {ps : List Item} {p : Item}
    (a : Tape d 6 (boxTape ps)) (nd : (boxIds ps).Nodup)
    (off : p.event.query.sep ∉ boxIds ps)
    (rd : d.lookup p.event.query.sep = some p.edges.divider) :
    Tape (publishBoxes d ps p) 6 (boxTape (ps++[p])) := by
  simp only [boxTape,List.map_append,List.map_singleton]
  apply a.append (z:=p.box) nd off
  · intro i m
    apply updField_lookup_ne
    rintro eq
    apply off
    exact (Option.some.inj eq) ▸ m
  rw [show p.box.1 = p.event.query.sep from rfl,updField_lookup_self _ _ rd]
  congr 1
  funext i; fin_cases i <;> rfl

theorem sites_rows {c : Heap} {ps : List Item} {p : Item}
    (nd : (ps.flatMap Item.addrs).Nodup) (old : ∀ b, Tape c 1 (sideTape ps b))
    (fresh : ∀ i ∈ p.addrs, i ∉ c) :
    ∀ b, Tape (publishSites c ps p) 1 (sideTape (ps++[p]) b) := by
  let rows := p.edges.rows p.base p.before .nil
  let g := insertRows c rows
  have keep (b) (i) (m : i ∈ sideIds ps b) : g.lookup i = c.lookup i :=
    lookup_insertRows (fun mem => fresh _ mem ((old b).read m))
  have addr : p.site.addr ∈ p.addrs := by simp [Item.addrs,Item.site,Edges.rows,Edges.site]
  have simple : (rows.map Prod.fst).Nodup := by simp [rows,Edges.rows,List.nodup_cons]
  intro b
  rw [side_append]
  by_cases eq : p.site.polarity = b
  · rw [ite_eq_left eq]
    unfold publishSites
    rw [eq]
    apply (old b).append (z:=p.header) (side_nodup nd _) (fun m => fresh _ addr ((old b).read m)) (keep b)
    rw [update_nil _ _ (show p.header.2 1 = .nil from rfl)]
    exact insertRows_read simple (by simp [rows,Item.header,Edges.rows,Item.site,Edges.site])
  rw [ite_eq_right eq,List.append_nil]
  apply (old b).move
  intro i m
  refine (updField_lookup_ne _ _ (fun e => eq ?_)).trans (keep b i m)
  have t := List.mem_of_getLast? e
  obtain ⟨a,ma,ha⟩ := List.mem_map.mp m
  unfold sideTape at ma
  obtain ⟨u,mu,eu⟩ := List.mem_map.mp ma
  obtain ⟨a,ma,ha'⟩ := List.mem_map.mp t
  unfold sideTape at ma
  obtain ⟨v,mv,ev⟩ := List.mem_map.mp ma
  have same : u.header.1 = v.header.1 :=
    (congrArg Prod.fst eu).trans (ha.trans (ha'.symm.trans (congrArg Prod.fst ev).symm))
  obtain rfl := item_disjoint nd (List.mem_filter.mp mu).1 (List.mem_filter.mp mv).1
    (header_mem u) (same.symm ▸ header_mem v)
  exact ((beq_iff_eq.mp (List.mem_filter.mp mv).2).symm.trans
    (beq_iff_eq.mp (List.mem_filter.mp mu).2))

end DCH.Unified.Merger.PhysMergerFinal.CrossingWire
