module
public import DCH.Unified.Merger.DisjointCoreBack.Search
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open GuardWindow.Queue GuardWindowBridge.Schedule
namespace Collect

abbrev Pair := Ticket × SearchResult
def event (p : Pair) := unpack p.1
def loc (p : Pair) := p.1.slot
def sep (p : Pair) := p.1.query.sep
def saved (p : Pair) (r : Row) : Row :=
  let c := contact p.1 p.2
  Function.update (Function.update (Function.update (Function.update r 0 (c 0)) 1 (c 1))
    2 (c 8)) 3 (c 9)

def transfer : Micro := .seqList [.read 0 2 1,.read 0 0 2,.read 0 1 3,.read 0 8 4,
  .read 0 9 5,.read 0 3 6,.free 0,.write 1 0 2,.write 1 1 3,.write 1 2 4,.write 1 3 5,.copy 6 0]
def loop := repeatWhileNeq 0 8 8 (transfer.toRoutine 8)

def Path (h : Heap) : List Pair → Prop
  | [] => True
  | p::ps => h.lookup (loc p) = some (contact p.1 p.2) ∧
    p.1.old 2 = .ptr (sep p) ∧ p.1.old 3 = headE (ps.map event) ∧ Path h ps

variable {s : Mem} {h f : Heap} {ps : List Pair} {p : Pair} {r : Row}

theorem step (cur : s.reg 0 = .ptr (loc p)) (a : Path s.heap (p::ps))
    (rd : s.heap.lookup (sep p) = some r) (ne : sep p ≠ loc p) :
    ∃ t, (transfer.toRoutine 8).Runs s t 23 s.size ∧
      t.heap = (s.heap.erase (loc p)).insert (sep p) (saved p r) ∧
      t.reg 0 = headE (ps.map event) ∧ t.reg 8 = s.reg 8 := by
  obtain ⟨lk,e,n,_⟩ := a
  let c := contact p.1 p.2
  let u := ((s.put 1 (.ptr (sep p))).put 2 (c 0)).put 3 (c 1)
  let w := ((u.put 4 (c 8)).put 5 (c 9)).put 6 (c 3)
  let t : Mem := ⟨(w.put 0 (c 3)).reg,(s.heap.erase (loc p)).insert (sep p) (saved p r)⟩
  have live := Finmap.mem_of_lookup_eq_some lk
  have a2 : c 2 = .ptr (sep p) := e
  have a3 : c 3 = headE (ps.map event) := n
  change s.heap.lookup (loc p) = some c at lk
  have ev : transfer.exec s = some t := by
    simp +decide [transfer,Step.seqList,Step.exec,Store.put,cur,lk,a2,live,Finmap.lookup_erase_ne ne,
      rd,t,w,u,saved,show contact p.1 p.2 = c from rfl]
  refine ⟨t,?_,rfl,a3,rfl⟩
  exact (Step.sound _ _ ev).1

def cells (ps : List Pair) := ps.map loc ++ ps.map sep
structure Done (h g : Heap) (ps : List Pair) : Prop where
  keys : g.keys = h.keys \ (ps.map loc).toFinset
  same : ∀ i ∉ cells ps, g.lookup i = h.lookup i
  rows : ∀ p ∈ ps, ∃ r, h.lookup (sep p) = some r ∧ g.lookup (sep p) = some (saved p r)

theorem Path.move (a : Path h ps) (eq : ∀ i ∈ ps.map loc, f.lookup i = h.lookup i) :
    Path f ps := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    exact ⟨(eq _ List.mem_cons_self).trans a.1,a.2.1,a.2.2.1,ih a.2.2.2
      (fun _ m => eq _ (.tail _ m))⟩

theorem run (a : Path s.heap ps) (unique : (ps.map loc).Nodup) (nd : (ps.map sep).Nodup)
    (apart : List.Disjoint (ps.map loc) (ps.map sep)) (live : ∀ p ∈ ps, sep p ∈ s.heap)
    (cur : s.reg 0 = headE (ps.map event)) (nil : s.reg 8 = .nil) :
    ∃ t, loop.Runs s t (25*ps.length+1) s.size ∧ Done s.heap t.heap ps := by
  induction ps generalizing s with
  | nil => exact ⟨s,whileNeq_done (cur.trans nil.symm),by simp,fun _ _ => rfl,by simp⟩
  | cons p ps ih =>
    obtain ⟨r,rd⟩ := Finmap.mem_iff.mp (live p List.mem_cons_self)
    have ne : sep p ≠ loc p := fun e => apart List.mem_cons_self (e ▸ List.mem_cons_self)
    obtain ⟨t,go,eq,top,keep⟩ := step cur a rd ne
    obtain ⟨l,ls⟩ := List.nodup_cons.mp unique
    obtain ⟨d,ds⟩ := List.nodup_cons.mp nd
    have same (i) (x : i ≠ loc p) (y : i ≠ sep p) : t.heap.lookup i = s.heap.lookup i := by
      rw [eq,Finmap.lookup_insert_of_ne _ y,Finmap.lookup_erase_ne x]
    have rest (q) (m : q ∈ ps) := same (sep q)
      (fun e => apart List.mem_cons_self (.tail _ (e ▸ List.mem_map_of_mem m)))
      (fun e => d (e ▸ List.mem_map_of_mem m))
    obtain ⟨u,run,out⟩ := ih (a.2.2.2.move (fun i m =>
      same _ (fun e => l (e ▸ m)) (fun e => apart (.tail _ m) (e.symm ▸ List.mem_cons_self)))) ls ds
      (by intro i m n; exact apart (.tail _ m) (.tail _ n))
      (fun q m => Finmap.mem_iff.mpr (by rw [rest q m];exact Finmap.mem_iff.mp (live _ (.tail _ m))))
      top (keep.trans nil)
    have diff : s.reg 0 ≠ s.reg 8 := by rw [cur,nil];simp [headE,Arena.front]
    have sz := go.output_size
    refine ⟨_,(whileNeq_step diff go run).mono (by simp;omega) (by omega),?_,?_,?_⟩
    · have mem := Finset.mem_erase.mpr ⟨ne,Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)⟩
      rw [out.keys,eq,keys_insert_eq,Finmap.keys_erase,Finset.insert_eq_of_mem mem]
      ext i;simp;tauto
    · intro i m
      simp only [cells,List.map_cons,List.mem_append,List.mem_cons,not_or] at m
      exact (out.same i (fun e => (List.mem_append.mp e).elim m.1.2 m.2.2)).trans
        (same i m.1.1 m.2.1)
    intro q m
    rcases List.mem_cons.mp m with rfl|mq
    · have off : sep q ∉ cells ps := fun m => (List.mem_append.mp m).elim
        (fun k => apart (.tail _ k) List.mem_cons_self) d
      exact ⟨_,rd,by rw [out.same _ off,eq,Finmap.lookup_insert]⟩
    obtain ⟨z,e,k⟩ := out.rows q mq
    exact ⟨_,(rest q mq).symm.trans e,k⟩

end Collect

end DCH.Unified.Merger.DisjointCoreBack
