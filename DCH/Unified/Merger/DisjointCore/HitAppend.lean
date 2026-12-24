module
public import DCH.Unified.Merger.DisjointCore.HitBuffer
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore.Hits
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical

variable {s : Mem} {x : Data} {root : ℕ} {h g f : Heap} {vs : Finset Loc}
  {tab : IncidentTable} {xs : List Loc}

open Placement

def insertHit : Micro := .seqList [.read 5 2 4,.read 4 6 4,.copy 0 1,.read 4 6 0,
  writeHit edgeFields,.copy 1 0]

private theorem cases_lt {us : List ℕ} (room : us.length < 4) :
    us = [] ∨ (∃ a, us = [a]) ∨ (∃ a b, us = [a,b]) ∨ ∃ a b c, us = [a,b,c] := by
  match us with
  | [] | [_] | [_,_] | [_,_,_] => simp
  | _::_::_::_::_ => simp at room;omega

private theorem append_exec {u : IncidentRec} {w : ℕ} {us : List ℕ}
    (cur : s.reg 0 = .ptr u.addr) (site : s.reg 1 = .ptr w)
    (lk : s.heap.lookup u.addr = some (incidentRow u)) (p : u.hitSites = hitArray us)
    (room : us.length < 4) :
    ∃ t, (writeHit edgeFields).exec s = some t ∧
      t.heap = s.heap.insert u.addr (incidentRow {u with hitSites := hitArray (us++[w])}) ∧
      t.reg 1 = .ptr w ∧ preserved s t := by
  have fields : ∀ k, incidentRow u (edgeFields k) = optPtr (hitArray us k) := by
    intro k;rw [← p];fin_cases k <;> rfl
  obtain ⟨t,ev,hp,_,r,n,k⟩ := writeHit_exec cur site lk fields room
  refine ⟨_,ev,hp.trans ?_,r.trans site,n,?_,k⟩
  · congr 1
    funext j
    simp only [incidentRow,p]
    rcases cases_lt room with rfl | ⟨a,rfl⟩ | ⟨a,b,rfl⟩ | ⟨a,b,d,rfl⟩ <;> fin_cases j <;> rfl
  rcases cases_lt room with rfl | ⟨a,rfl⟩ | ⟨a,b,rfl⟩ | ⟨a,b,d,rfl⟩ <;>
    simp +decide [writeHit,freeSlot,Step.exec,Store.put,cur,site,lk,fields,hitArray,optPtr] at ev <;>
    subst t <;> rfl

variable {z : SiteData} {hi : Bool} {l : Line} {v w : Loc} {a : Buffer}

theorem insert_exec (graph : Graph x root h) (place : Placement h g x.all.toFinset (table x tab a))
    (sp : Split s.heap g f) (cur : s.reg 0 = .ptr z.addr) (ptr : s.reg 5 = .ptr l.addr)
    (lk : s.heap.lookup l.addr = some (lineRow l)) (mem : v ∈ x.all)
    (kind : (z.endAt hi).kind = .established) (row : (z.endAt hi).line = some l)
    (one : l.hitA = some v) (two : l.hitB = some w)
    (cap : ∀ u ∈ x.all, (push a z hi u).length ≤ 4) :
    ∃ t k, insertHit.exec s = some t ∧ Split t.heap k f ∧
      Placement h k x.all.toFinset (table x tab (push a z hi)) ∧ t.reg 0 = s.reg 0 ∧ preserved s t := by
  let u := table x tab a v
  let y := (((s.put 4 (.ptr v.cache)).put 4 (.ptr v.addr)).put 1 (.ptr z.addr)).put 0 (.ptr u.addr)
  have room := cap v mem
  rw [push_hit kind row one two,ite_eq_left rfl,List.length_append,List.length_singleton] at room
  have n := List.mem_toFinset.mpr mem
  obtain ⟨⟨r,rd,link,_⟩,get⟩ := place.indexed graph mem n
  have read : s.heap.lookup u.addr = some (incidentRow u) := sp.read get
  obtain ⟨t,ev,hp,id_,keep⟩ := append_exec (s:=y) rfl (w:=z.addr) rfl read (packed mem) (by omega)
  let out := {u with hitSites := hitArray (a v ++ [z.addr])}
  refine ⟨t.put 0 (t.reg 1),g.insert u.addr (incidentRow out),?_,?_,?_,id_.trans cur.symm,keep⟩
  · have first : (lineRow l : Row) 2 = .ptr v.cache := by simp [lineRow,one,optPtr]
    change r 6 = .ptr u.addr at link
    simp +decide [insertHit,Step.seqList,Step.exec,Store.put,cur,ptr,lk,first,
      sp.read (place.cache v n),show (cached v : Row) 6 = .ptr v.addr from rfl,sp.read rd,link]
    simp +decide [y,Store.put] at ev
    rw [ev];rfl
  · change Split t.heap _ _
    rw [hp]
    exact sp.insert (sp.sep _ (Finmap.mem_of_lookup_eq_some get)) (incidentRow out)
  rw [update kind row one two mem]
  exact place.replace graph mem (u:=out) rfl

end DCH.Unified.Merger.DisjointCore.Hits
