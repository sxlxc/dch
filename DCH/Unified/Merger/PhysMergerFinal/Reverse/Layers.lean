module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Plan
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion CertRefine Decode
open SplitterFast (fastSplitter)

open TieBookWrapper (Split)
open DCH.Unified.JoinDelete Cleanup
variable {h f g b b' : Heap} {x : Data} {sd : Bool} {es : List Entry} {e : Entry}
  {is js : List ℕ} {d : BoundRec} {i : ℕ} {row : TieBookWrapper.Row}

theorem identical (h : Heap) : Region h h [] :=
  ⟨by simp,by simp,by simp,fun _ _ lk => lk⟩

theorem layer_one (reg : Region h f [i]) (rd : h.lookup i = some row) :
    h = f.insert i row := by
  apply Finmap.ext_lookup
  intro j
  by_cases eq : j = i
  · subst j;rw [Finmap.lookup_insert,rd]
  rw [Finmap.lookup_insert_of_ne _ eq]
  by_cases m : j ∈ f
  · exact (Refine.projected reg _ m).symm
  rw [Finmap.lookup_eq_none.mpr m]
  exact Finmap.lookup_eq_none.mpr (by simp [reg.domain,eq,m])

theorem extend (reg : Region h f (i :: is)) (rd : h.lookup i = some row) :
    ∃ g, h = g.insert i row ∧ i ∉ g ∧ Region g f is := by
  obtain ⟨g,one,tail⟩ := Region.partition (xs:=[i]) (ys:=is) reg
  exact ⟨g,layer_one one rd,one.free i List.mem_cons_self,tail⟩

theorem reduce (reg : Region h f (is ++ js)) (part : Split h g b)
    (keys : ∀ i, i ∈ g ↔ i ∈ is) : Region b f js := by
  obtain ⟨mid,first,rest⟩ := reg.partition
  have eq : g.keys = is.toFinset := by
    ext i
    rw [Finmap.mem_keys,List.mem_toFinset,keys]
  rwa [←first.unique_base (Region.of_split part eq first.unique)]

theorem Links.move (links : Links h es)
    (keep : ∀ i ∈ es.flatMap Entry.ids, g.lookup i = h.lookup i) : Links g es := by
  induction es with
  | nil => trivial
  | cons e es ih =>
    exact ⟨(keep _ (List.mem_append_left _ e.mem)).trans links.1,
      ih links.2 (fun _ m => keep _ (List.mem_append_right _ m))⟩

theorem sheet_move (rows : Region g f (es.flatMap Entry.ids))
    (links : Links h es) (live : ∀ e ∈ es, Entry.live x sd h e)
    (keep : ∀ i ∈ es.flatMap Entry.ids, g.lookup i = h.lookup i) : Sheet x sd f g es := by
  refine ⟨rows,links.move keep,fun e m => Entry.live_tail (live _ m) ?_⟩
  exact fun _ mi => keep _ (List.mem_flatMap.mpr ⟨e,m,List.mem_of_mem_tail mi⟩)

theorem Sheet.detach (s : Sheet x sd f h (e::es)) (reg : Region h g e.ids) :
    Sheet x sd f g es := by
  obtain ⟨_,first,rest⟩ := Region.partition (xs:=e.ids) (ys:=es.flatMap Entry.ids) s.rows
  rw [first.unique_base reg] at rest
  exact sheet_move rest s.links.2 (fun _ m => s.live _ (.tail _ m))
    (fun _ m => Refine.projected reg _ ((rest.domain _).mpr (.inl m)))

theorem Sheet.peel (s : Sheet x sd f h (e::es)) :
    ∃ g b, h = g.insert e.addr (e.row (cur es)) ∧ e.addr ∉ g ∧
      Sheet x sd b g es ∧ Region b f e.ids.tail ∧ Entry.live x sd b e := by
  have reg := s.rows
  rw [List.flatMap_cons,e.head,List.cons_append] at reg
  obtain ⟨g,one,tail⟩ := Region.partition (xs:=[e.addr]) (ys:=e.ids.tail ++ es.flatMap Entry.ids) reg
  obtain ⟨b,rows,body⟩ := tail.move.partition
  refine ⟨g,b,layer_one one s.links.1,one.free _ List.mem_cons_self,?_,body,?_⟩
  · exact sheet_move rows s.links.2 (fun _ m => s.live _ (.tail _ m))
      (fun _ m => Refine.projected one _ ((rows.domain _).mpr (.inl m)))
  apply Entry.live_tail (s.live _ List.mem_cons_self)
  exact fun _ m => Refine.projected (one.compose rows) _ ((body.domain _).mpr (.inl m))

theorem Sheet.drop (s : Sheet x sd b h es) (base : Region b f is) (part : Split h g b')
    (keys : ∀ i, i ∈ g ↔ i ∈ is) : Sheet x sd f b' es := by
  have rows := reduce (s.rows.compose base).move part keys
  apply sheet_move rows s.links s.live
  exact fun _ m => Refine.projected (Region.of_split part
    (by ext i;rw [Finmap.mem_keys,List.mem_toFinset,keys]) base.unique) _
      ((rows.domain _).mpr (.inl m))

theorem owned_bound (d : BoundRec) (i : ℕ) :
    i ∈ descriptor d .nil ↔ i ∈ boundaryIds d := by
  cases eq : d.line <;> simp [descriptor,DisjointCore.single,lineHeap,boundaryIds,eq,Finmap.notMem_empty,or_comm]

theorem layer_bound (reg : Region h f (boundaryIds d ++ is)) (rd : EndRows h d) :
    ∃ g, isolated d .nil ∧ Split h (descriptor d .nil) g ∧ Region g f is := by
  have own : isolated d .nil := by
    have nd := (List.nodup_append.mp reg.unique).1
    cases eq : d.line <;>
      simp [boundaryIds,Cleanup.isolated,lineHeap,DisjointCore.single,eq,Finmap.Disjoint,Finmap.notMem_empty] at nd ⊢
    grind only
  have inside : Seed.Contains (descriptor d .nil) h := by
    intro i r hit
    have m := (owned_bound d i).mp (Finmap.mem_of_lookup_eq_some hit)
    rcases List.mem_cons.mp m with rfl|m
    · have look : (descriptor d .nil).lookup d.addr = some (boundRow d) :=
        TieBookWrapper.rightRead own (Finmap.lookup_insert _)
      exact rd.1.trans (look.symm.trans hit)
    obtain ⟨l,ml,rfl⟩ := (show ∃ l, d.line = some l ∧ l.addr = i by simpa using m)
    have look : (descriptor d .nil).lookup l.addr = some (lineRow l) := by
      apply TieBookWrapper.leftRead
      rw [ml];exact Finmap.lookup_insert _
    exact (rd.2 l ml).trans (look.symm.trans hit)
  obtain ⟨g,part,_⟩ := DisjointCoreFront.separate inside
  exact ⟨g,own,part,reduce reg part (owned_bound d)⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
