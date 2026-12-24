module
public import DCH.Unified.Merger.PhysMergerFinal.CrossingWire.Publish

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.CrossingWire
open PointerMachine HeapFrame DCH.Unified.JoinDelete DisjointCore DisjointCoreBack
open TieBookWrapper (Heap Row Split)
open GuardWindowBridge.Schedule
open FingerTree24Mut (Step)
open scoped Classical

theorem Edges.Ready.move {q : Edges} {h g : Heap} {e : Event} (a : q.Ready h e)
    (read : ∀ i r, h.lookup i = some r → g.lookup i = some r) : q.Ready g e := by
  have row {j : Fin 10} {u : ℕ} {w : Word} (m : ∃ r, h.lookup u = some r ∧ r j = w) :
      ∃ r, g.lookup u = some r ∧ r j = w := by
    obtain ⟨r,lk,eq⟩ := m
    exact ⟨r,read _ _ lk,eq⟩
  exact ⟨row a.ca,row a.cb,row a.cc,row a.cd,row a.node,row a.side,a.src,a.dst,a.distinct⟩

theorem Inventory.step {s : WireStore} {d c f : Heap} {ps : List Item} {e : Event} {q : Edges}
    (inv : Inventory s d c f ps) (good : q.Ready f e)
    (cur : s.reg 0 = .ptr e.slot) (event : f.lookup e.slot = some e.row)
    (sep : e.row 2 = .ptr e.query.sep) (rd : d.lookup e.query.sep = some q.divider)
    (off : e.query.sep ∉ boxIds ps) :
    let p := newItem s e q ps
    let t := publishItem s e q ps
    (wireStep.toRoutine 8).Runs s t wireStep.cost (s.size+5) ∧
      Inventory t (publishBoxes d ps p) (publishSites c ps p) f (ps++[p]) := by
  intro p t
  have erd := lookup_frame inv.split (TieBookWrapper.rightRead inv.disjoint event)
  have ee := Finmap.mem_of_lookup_eq_some event
  have dd := Finmap.mem_of_lookup_eq_some rd
  have dOff := inv.disjoint _ dd
  have ec : e.slot ∉ c := fun m => inv.split.sep _ m (Finmap.mem_union.mpr (.inr ee))
  have dc : e.query.sep ∉ c := fun m => inv.split.sep _ m (Finmap.mem_union.mpr (.inl dd))
  have eb : e.slot ∉ d := fun m => inv.disjoint _ m ee
  have bs (i : ℕ) (m : i ∈ (boxIds ps).getLast?) := inv.boxRows.read (tapeLast m)
  have cs (i : ℕ) (m : i ∈ (sideIds ps q.source.side).getLast?) := (inv.siteRows _).read (tapeLast m)
  have toD {i : ℕ} (m : i ∈ d) : i ∈ s.heap :=
    inv.split.eq ▸ Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl m)))
  have toC {i : ℕ} (m : i ∈ c) : i ∈ s.heap := inv.split.eq ▸ Finmap.mem_union.mpr (.inl m)
  have exec := wireStep_exec (good.move (fun _ _ lk =>
      lookup_frame inv.split (TieBookWrapper.rightRead inv.disjoint lk))) cur inv.nil erd sep
    (lookup_frame inv.split (TieBookWrapper.leftRead rd)) (inv.siteTail _) inv.boxTail
    (fun _ m => toC (cs _ m)) (fun _ m => toD (bs _ m)) ⟨fun m => ec (cs _ m),fun m => dc (cs _ m)⟩
    (fun m => eb (bs _ m)) (fun eq => dOff (eq ▸ ee))
  let rows := p.edges.rows p.base p.before .nil
  have fresh : ∀ i ∈ p.addrs, i ∉ s.heap := allocation_fresh
  have al : Split (CrossingWire.allocated s e q).heap (insertRows c rows) (d ∪ f) := by
    have eq := inv.siteTail q.source.side
    change Split (insertRows s.heap (q.rows p.base (s.reg (siteTailReg q.source.side)) .nil)) _ _
    rw [eq]
    exact insertRows_split inv.split (fun i m n => fresh i m (inv.split.eq ▸ Finmap.mem_union.mpr (.inr n)))
  have linked := al.poke (n := (sideIds ps q.source.side).getLast?)
    (fun i eq => by
      have live : i ∈ c := cs i (by rw [eq]; rfl)
      rw [← Finmap.mem_keys,insertRows_keys]
      exact Finset.mem_union_left _ (Finmap.mem_keys.mpr live)) 1 (.ptr p.site.addr)
  have split : Split t.heap (publishSites c ps p) (publishBoxes d ps p ∪ f) :=
    putDividers linked inv.disjoint (boxIds ps).getLast? dd bs
  have pk : (publishSites c ps p).keys = c.keys ∪ p.addrs.toFinset := by
    rw [publishSites,updField_keys,insertRows_keys]; rfl
  have nt : p.addrs.Nodup := by simp [Item.addrs,Edges.rows,List.nodup_cons]
  have unique : ((ps++[p]).flatMap Item.addrs).Nodup := by
    simp only [List.flatMap_append,List.flatMap_singleton,List.nodup_append]
    exact ⟨inv.unique,nt,fun i m j n eq => fresh i (eq ▸ n)
      (toC (Finmap.mem_keys.mp (inv.allocated.symm ▸ List.mem_toFinset.mpr m)))⟩
  have control := publish_control s e q ps
  have top := publish_box (e:=e) (q:=q) inv.boxHead
  have sides := publish_side (e:=e) (q:=q) inv.siteHead inv.siteTail
  refine ⟨(Step.sound _ _ exec).1,split,TieBookWrapper.sepKeys (boxes_keys ..) inv.disjoint,
    ?_,unique,?_,boxes_rows inv.boxRows inv.boxUnique off rd,sites_rows inv.unique inv.siteRows
      (fun i m n => fresh i m (toC n)),?_,top.1,top.2,fun b => (sides b).1,
      fun b => (sides b).2,control.2.trans inv.nil⟩
  · simp [pk,inv.allocated]
  · rw [boxIds_append,List.nodup_append]
    exact ⟨inv.boxUnique,by simp,fun i mi j mj eq => off ((List.mem_singleton.mp mj) ▸ (eq ▸ mi))⟩
  intro u mu r mr
  have mem (k : Item) {a : ℕ × Row} (ha : a ∈ k.body) : a ∈ k.edges.rows k.base k.before .nil :=
    List.mem_of_mem_take ha
  have away : (sideIds ps p.site.polarity).getLast? ≠ some r.1 := by
    intro eq
    have old := List.mem_of_getLast? eq
    obtain ⟨a,ma,ea⟩ := List.mem_map.mp old
    unfold sideTape at ma
    obtain ⟨v,mv,ev⟩ := List.mem_map.mp ma
    exact body_not_header unique mu (List.mem_append_left _ (List.mem_filter.mp mv).1) mr
      ((congrArg Prod.fst ev).trans ea).symm
  rw [publishSites,updField_lookup_ne _ _ away]
  rcases List.mem_append.mp mu with m|m
  · have lk := inv.bodyRows _ m _ mr
    exact (lookup_insertRows (fun n => fresh r.1 n
      (toC (Finmap.mem_of_lookup_eq_some lk)))).trans lk
  have eq : u = p := by simpa using m
  subst u
  exact insertRows_read nt (mem _ mr)

end DCH.Unified.Merger.PhysMergerFinal.CrossingWire
