module
public import DCH.Unified.Merger.DisjointCore.Hull
public import DCH.Unified.Merger.TieBookWrapper.Tape
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

namespace Report
open TieBookWrapper (Tape Split payload bit Mem Micro)
open FingerTree24Mut (Step)

variable {v : TieBookWrapper.Data} {h a f : Heap} {w : Word} {ps : List Point} {p : Point}

def cell (v : TieBookWrapper.Data) (p : Point) (w : Word) : Row :=
  mkRow (.ptr (v p).base) w .nil (.ptr (v p).inner) (bit (v p).side) .nil .nil .nil .nil .nil

theorem prepend {i : ℕ} (tape : Tape v a w ps) (fresh : i ∉ a) :
    Tape v (a.insert i (cell v p w)) (.ptr i) (p::ps) := by
  obtain ⟨ids,keys,nd,links,rel⟩ := tape.rows
  have ni : i ∉ ids := fun m => fresh (Finmap.mem_keys.mp (keys.symm ▸ List.mem_toFinset.mpr m))
  refine ⟨i::ids,by rw [keys_insert_eq,keys,List.toFinset_cons],List.nodup_cons.mpr ⟨ni,nd⟩,
    ⟨rfl,_,Finmap.lookup_insert _,links.mono ?_⟩,
    .cons ⟨_,Finmap.lookup_insert _,rfl,rfl,rfl⟩ (rel.imp ?_)⟩
  · intro j m
    exact Finmap.lookup_insert_of_ne _ (fun e => ni (e ▸ m))
  rintro q j ⟨r,lk,rest⟩
  have ne : j ≠ i := fun e => fresh (e ▸ Finmap.mem_of_lookup_eq_some lk)
  exact ⟨_,(Finmap.lookup_insert_of_ne _ ne).trans lk,rest⟩

def current (v : TieBookWrapper.Data) : List Point → Word
  | [] => .nil
  | q::_ => .ptr (v q).base

theorem peek (path : Path v h w ps) :
    ∃ i r, w = .ptr i ∧ h.lookup i = some r ∧ r 0 = current v ps := by
  cases ps with
  | nil => exact path
  | cons q qs =>
    obtain ⟨r,e,l,b,_⟩ := path
    exact ⟨_,_,e,l,b⟩

def push : Micro := .seqList [.read 1 4 4,.read 1 9 5,.read 5 0 6,.alloc 3,.write 3 0 2,.write 3 1 0,.write 3 3 1,
  .write 3 4 4,.copy 3 0,.copy 5 1,.copy 6 2]

theorem push_runs {s : Mem} {acc : List Point} (part : Split s.heap a (h ∪ f))
    (tape : Tape v a (s.reg 0) acc) (path : Path v h (s.reg 1) (p::ps))
    (base : s.reg 2 = current v (p::ps)) :
    ∃ t g, (push.toRoutine 8).Runs s t 21 (s.size+1) ∧ Split t.heap g (h ∪ f) ∧
      Tape v g (t.reg 0) (p::acc) ∧ Path v h (t.reg 1) ps ∧ t.reg 2 = current v ps ∧
      t.reg 8 = s.reg 8 ∧ t.reg 9 = s.reg 9 := by
  obtain ⟨r,cur,lk,_,side,rest⟩ := path
  obtain ⟨j,z,nx,lz,bz⟩ := peek rest
  have read {i row} (l : h.lookup i = some row) : s.heap.lookup i = some row := by
    rw [part.eq]
    exact rightRead part.sep (leftRead l)
  let i := s.heap.keys.sup Nat.succ
  let u := ((((s.put 4 (r 4)).put 5 (r 9)).put 6 (z 0)).put 3 (.ptr i)).put 0 (.ptr i)
  let t : Mem := ⟨((u.put 1 (r 9)).put 2 (z 0)).reg,s.heap.insert i (cell v p (s.reg 0))⟩
  have rd := read lk
  have ev : push.exec s = some t := by
    simp +decide [push,Step.seqList,Step.exec,Store.put,t,u,i,cur,rd,nx,read lz,base,side,current]
    congr 1
    funext k
    fin_cases k <;> rfl
  obtain ⟨na,nf⟩ := part.fresh (fresh_notMem_heap _)
  refine ⟨t,_,(Step.sound _ _ ev).1,part.insert nf _,?_,?_,?_,?_,?_⟩
  · simpa +decide [t,u,Store.put] using prepend (p:=p) tape na
  all_goals simp +decide [t,u,Store.put,rest,bz]

end Report

end DCH.Unified.Merger.DisjointCore
