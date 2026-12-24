module
public import DCH.Unified.Merger.DisjointCore.Unplace
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore.Placement
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical

variable {s : Mem} {x : Data} {root : ℕ} {h g f : Heap} {vs : Finset Loc}
  {tab : IncidentTable} {v : Loc} {r : Row}

def save : Micro := .seqList [.read 0 1 1,.read 0 2 2,.read 0 6 5,.write 2 7 5]
def push : Micro := .seq save (.seq allocIncident (.copy 1 0))
def pop : Micro := .seqList [.read 0 1 1,.read 0 2 2,.read 0 6 6,.read 2 7 5,
  .clear 7,.write 2 7 7,.write 0 6 5,.free 6,.copy 1 0]

def preserved (s t : Mem) := t.reg 8 = s.reg 8 ∧ t.reg 9 = s.reg 9 ∧ t.reg 15 = s.reg 15

theorem push_runs (a : Placement h g vs tab) (graph : Graph x root h)
    (sub : ∀ w ∈ vs, w ∈ x.all) (m : v ∈ x.all) (out : v ∉ vs) (lk : h.lookup v.addr = some r)
    (sp : Split s.heap g f) (cur : s.reg 0 = .ptr v.addr) :
    ∃ t g' i, (push.toRoutine 8).Runs s t 13 (s.size+1) ∧ Split t.heap g' f ∧
      Placement h g' (insert v vs) (extend tab v (.blank i)) ∧
      t.reg 0 = r 1 ∧ preserved s t := by
  obtain ⟨ca,r',rd,link,anchor,_⟩ := graph.baseRows m
  have eq := Option.some.inj (rd.symm.trans lk)
  subst r'
  have off := away graph sub m out
  have l := a.old (Finmap.mem_of_lookup_eq_some lk)
  have c := a.old (Finmap.mem_of_lookup_eq_some ca)
  have loc := sp.read ((a.keep _ (Finmap.mem_of_lookup_eq_some lk) (fun w n => (off w n).1)).trans lk)
  have cache := sp.read ((a.keep _ (Finmap.mem_of_lookup_eq_some ca) (fun w n => (off w n).2)).trans ca)
  let base := s.heap.insert v.cache (cached v)
  let i := base.keys.sup Nat.succ
  have fr : i ∉ base := fresh_notMem_heap _
  have old : i ∉ s.heap := fun e => fr (Finmap.mem_insert.mpr (.inr e))
  have ne : v.addr ≠ i := fun e => old (e ▸ Finmap.mem_of_lookup_eq_some loc)
  have nc := (graph.separate m m).1
  let t : Mem := ⟨(((((s.put 1 (r 1)).put 2 (.ptr v.cache)).put 5 (optPtr v.incident)).put 6
    (.ptr i)).put 0 (r 1)).reg,mount s.heap v r (.blank i)⟩
  have ev : push.exec s = some t := by
    simp +decide [push,save,allocIncident,Step.seqList,Step.exec,Store.put,cur,loc,link,anchor,cache,
      t,mount,show (IncidentRec.blank i).addr = i from rfl,incident_blank,pinned,show Function.update (cacheRow v) 7 (optPtr v.incident) = cached v from rfl,show (s.heap.insert v.cache (cached v)).keys.sup Nat.succ = i from rfl,
      Finmap.lookup_insert_of_ne _ nc,Finmap.lookup_insert_of_ne _ ne]
    rw [Finmap.insert_insert_of_ne _ ne]
  have free := sp.fresh old
  exact ⟨t,_,i,(Step.sound _ _ ev).1,((sp.insert (sp.sep _ c) (cached v)).insert
    (sp.sep _ l) (pinned r (.blank i))).insert free.2 (incidentRow (.blank i)),
    a.add graph sub m out lk free.1,rfl,rfl,rfl,rfl⟩

theorem pop_runs (a : Placement h g (insert v vs) tab) (graph : Graph x root h)
    (sub : ∀ w ∈ vs, w ∈ x.all) (m : v ∈ x.all) (out : v ∉ vs) (lk : h.lookup v.addr = some r)
    (sp : Split s.heap g f) (cur : s.reg 0 = .ptr v.addr) :
    ∃ t g', (pop.toRoutine 8).Runs s t 17 s.size ∧ Split t.heap g' f ∧
      Placement h g' vs tab ∧ t.reg 0 = r 1 ∧ preserved s t := by
  obtain ⟨ca,r',rd,link,anchor,_⟩ := graph.baseRows m
  have eq := Option.some.inj (rd.symm.trans lk)
  subst r'
  have l := a.old (Finmap.mem_of_lookup_eq_some lk)
  have c := a.old (Finmap.mem_of_lookup_eq_some ca)
  have n : v ∈ insert v vs := Finset.mem_insert_self ..
  have loc := sp.read (a.loc _ n _ lk)
  have cache := sp.read (a.cache _ n)
  have live := Finmap.mem_of_lookup_eq_some (a.rows _ n)
  have nc := (graph.separate m m).1
  let t : Mem := ⟨(((((((s.put 1 (r 1)).put 2 (.ptr v.cache)).put 6 (.ptr (tab v).addr)).put 5
    (optPtr v.incident)).put 7 .nil).put 0 (r 1)).reg),unmount s.heap v r (tab v)⟩
  have clean : Function.update (cached v) 7 .nil = cacheRow v := by
    rw [cached,Function.update_idem]
    exact Function.update_eq_self 7 (cacheRow v)
  have undo : Function.update (pinned r (tab v)) 6 (optPtr v.incident) = r := by
    rw [pinned,Function.update_idem,← anchor,Function.update_eq_self]
  have ev : pop.exec s = some t := by
    simp +decide [pop,Step.seqList,Step.exec,Store.put,cur,loc,cache,
      show pinned r (tab v) 1 = r 1 from rfl,show pinned r (tab v) 2 = .ptr v.cache from link,
      show pinned r (tab v) 6 = .ptr (tab v).addr from rfl,
      show cached v 7 = optPtr v.incident from rfl,clean,undo,Finmap.lookup_insert_of_ne _ nc,
      Finmap.mem_of_lookup_eq_some (sp.read (a.rows _ n)),t,unmount]
  exact ⟨t,_,(Step.sound _ _ ev).1,((sp.insert (sp.sep _ c) (cacheRow v)).insert
    (sp.sep _ l) r).erase (Finmap.mem_insert.mpr (.inr (Finmap.mem_insert.mpr (.inr live)))),
    a.remove graph sub m out lk,rfl,rfl,rfl,rfl⟩

end DCH.Unified.Merger.DisjointCore.Placement
