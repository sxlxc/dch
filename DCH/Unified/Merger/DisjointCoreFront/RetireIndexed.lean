module
public import DCH.Unified.Merger.DisjointCoreFront.Retire
public import DCH.Unified.Merger.DisjointCore.Live
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical


open DisjointCore Placement
open InitLane (Wide)

def unpinPivot : Step 35 10 := .seqList [.read 0 6 27,.read 0 2 28,.read 28 7 29,
  .clear 30,.write 28 7 30,.write 0 6 29,.free 27]

def retireIndexedPivot := Routine.seq 8 (unpinPivot.toRoutine 8) retirePivot

variable {x : Data} {r : ℕ} {h g f : Heap} {tab : IncidentTable} {a : Anchors} {s : Wide}

theorem unpinPivot_runs (live : LiveGraph x r h g tab) (part : Split s.heap g f)
    (m : a.pivot ∈ x.all) (rd : Readable h a) (cur : s.reg 0 = .ptr a.pivot.addr) :
    ∃ t, (unpinPivot.toRoutine 8).Runs s t 13 s.size ∧
      Split t.heap (unmount g a.pivot a.row (tab a.pivot)) f ∧
      Readable (unmount g a.pivot a.row (tab a.pivot)) a ∧
      t.reg 0 = .ptr a.pivot.addr ∧ t.reg 1 = s.reg 1 ∧ t.reg 9 = s.reg 9 := by
  let v := a.pivot
  let u := tab v
  have p := live.placed
  have n := List.mem_toFinset.mpr m
  have l := part.read (p.loc _ n _ rd.loc)
  have c := part.read (p.cache _ n)
  have idx := Finmap.mem_of_lookup_eq_some (p.rows _ n)
  have valid := Finmap.mem_of_lookup_eq_some (part.read (p.rows _ n))
  obtain ⟨nc,nl,cl⟩ := rd.distinct
  let t : Wide := ⟨((((s.put 27 (.ptr u.addr)).put 28 (.ptr v.cache)).put 29
    (optPtr v.incident)).put 30 .nil).reg,unmount s.heap v a.row u⟩
  have clean : Function.update (cached v) 7 .nil = cacheRow v := by
    rw [cached,Function.update_idem]
    exact Function.update_eq_self 7 (cacheRow v)
  have undo : Function.update (pinned a.row u) 6 (optPtr v.incident) = a.row := by
    rw [pinned,Function.update_idem]
    exact Function.update_eq_self 6 a.row
  have ev : unpinPivot.exec s = some t := by
    change s.heap.lookup v.addr = some (pinned a.row u) at l
    change s.heap.lookup v.cache = some (cached v) at c
    change s.reg 0 = .ptr v.addr at cur
    change u.addr ∈ s.heap at valid
    simp +decide [unpinPivot,Step.seqList,Step.exec,Store.put,cur,l,c,t,unmount,
      show pinned a.row u 2 = .ptr v.cache from rfl,show pinned a.row u 6 = .ptr u.addr from rfl,
      show cached v 7 = optPtr v.incident from rfl,clean,undo,valid,
      Finmap.lookup_insert_of_ne _ (show v.addr ≠ v.cache from cl)]
  have fresh {i} (mem : i ∈ h) : i ≠ u.addr := fun e => p.fresh _ n (e ▸ mem)
  have ca := Finmap.mem_of_lookup_eq_some rd.cache
  have lo := Finmap.mem_of_lookup_eq_some rd.loc
  refine ⟨t,(Step.sound _ _ ev).1,((part.insert (part.sep _ (p.old ca)) (cacheRow v)).insert
    (part.sep _ (p.old lo)) a.row).erase
    (Finmap.mem_insert.mpr (.inr (Finmap.mem_insert.mpr (.inr idx)))),?_,cur,rfl,rfl⟩
  obtain ⟨q,lk,more⟩ := rd.node
  refine ⟨?_,?_,⟨q,?_,more⟩,rd.distinct⟩
  · exact (Finmap.lookup_erase_ne (fresh lo)).trans (Finmap.lookup_insert _)
  · exact (Finmap.lookup_erase_ne (fresh ca)).trans
      ((Finmap.lookup_insert_of_ne _ cl.symm).trans (Finmap.lookup_insert _))
  exact (Finmap.lookup_erase_ne (fresh (Finmap.mem_of_lookup_eq_some lk))).trans
    ((Finmap.lookup_insert_of_ne _ nl.symm).trans ((Finmap.lookup_insert_of_ne _ nc.symm).trans
      (internal live.graph p (.inl (List.mem_map_of_mem m)) lk)))

theorem retireIndexedPivot_runs (live : LiveGraph x r h g tab) (part : Split s.heap g f)
    (m : a.pivot ∈ x.all) (rd : Readable h a) (cur : s.reg 0 = .ptr a.pivot.addr) :
    ∃ t, retireIndexedPivot.Runs s t 49 s.size ∧
      Split t.heap (a.rest (g.erase (tab a.pivot).addr)) f ∧
      Saved a (s.reg 9) (bank t) ∧ Loaded a t ∧ t.reg 0 = s.reg 1 := by
  obtain ⟨y,one,sp,read,head,pkt,top⟩ := unpinPivot_runs live part m rd cur
  obtain ⟨t,two,out,k⟩ := retirePivot_runs sp read head
  rw [top,pkt] at k
  refine ⟨t,(Routine.seq_runs 8 one two).mono le_rfl (max_le le_rfl one.output_size),?_,k⟩
  suffices a.rest (unmount g a.pivot a.row (tab a.pivot)) =
      a.rest (g.erase (tab a.pivot).addr) by rwa [← this]
  apply Finmap.ext_lookup
  intro i
  by_cases m₁ : i = a.pivot.addr
  · subst i;simp [Anchors.rest]
  by_cases m₂ : i = a.pivot.cache
  · subst i;simp [Anchors.rest,Finmap.lookup_erase_ne m₁]
  by_cases m₃ : i = a.pivot.node
  · subst i;simp [Anchors.rest,Finmap.lookup_erase_ne m₁,Finmap.lookup_erase_ne m₂]
  by_cases m₄ : i = (tab a.pivot).addr
  · subst i;simp [Anchors.rest,unmount,Finmap.lookup_erase_ne m₁,Finmap.lookup_erase_ne m₂,
      Finmap.lookup_erase_ne m₃]
  simp only [Anchors.rest,unmount,Finmap.lookup_erase_ne m₁,Finmap.lookup_erase_ne m₂,
    Finmap.lookup_erase_ne m₃,Finmap.lookup_erase_ne m₄,Finmap.lookup_insert_of_ne _ m₁,
    Finmap.lookup_insert_of_ne _ m₂]

end DCH.Unified.Merger.DisjointCoreFront
