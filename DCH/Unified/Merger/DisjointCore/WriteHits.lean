module
public import DCH.Unified.Merger.DisjointCore.IndexedOwner
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical

def freeSlot (j : Fin 10) (more : Micro) : Micro :=
  .seq (.read 0 j 2) (.ifEq 2 3 (.write 0 j 1) more)

/-- Stop at the first vacancy. A full row stays intact, including slot nine. -/
def writeHit (f : Fin 4 → Fin 10) : Micro := .seq (.clear 3)
  (freeSlot (f 0) (freeSlot (f 1) (freeSlot (f 2) (freeSlot (f 3) .skip))))

def edgeFields : Fin 4 → Fin 10 := ![6,7,8,9]
def cutFields : Fin 4 → Fin 10 := ![3,4,5,6]
def hitArray (xs : List ℕ) : HitSites := fun k => xs[k.val]?

variable {s : Mem} {i w : ℕ} {r : Row} {xs : List ℕ} {f : Fin 4 → Fin 10}

private theorem small (room : xs.length < 4) : xs = [] ∨ (∃ a, xs = [a]) ∨ (∃ a b, xs = [a,b]) ∨
      ∃ a b c, xs = [a,b,c] := by
    match xs with
    | [] => simp
    | [_] => simp
    | [_,_] => simp
    | [_,_,_] => simp
    | _::_::_::_::_ => simp at room;omega

theorem writeHit_exec (cur : s.reg 0 = .ptr i) (site : s.reg 1 = .ptr w)
    (lk : s.heap.lookup i = some r) (packed : ∀ k, r (f k) = optPtr (hitArray xs k))
    (room : xs.length < 4) :
    ∃ t, (writeHit f).exec s = some t ∧
      t.heap = s.heap.insert i (Function.update r (f ⟨xs.length,room⟩) (.ptr w)) ∧
      t.reg 0 = s.reg 0 ∧ t.reg 1 = s.reg 1 ∧ t.reg 8 = s.reg 8 ∧ t.reg 15 = s.reg 15 := by
  rcases small room with rfl | ⟨a,rfl⟩ | ⟨a,b,rfl⟩ | ⟨a,b,c,rfl⟩ <;>
    simp +decide [writeHit,freeSlot,Step.exec,Store.put,cur,site,lk,packed,hitArray,optPtr]

theorem writeHit_runs (cur : s.reg 0 = .ptr i) (site : s.reg 1 = .ptr w)
    (lk : s.heap.lookup i = some r) (packed : ∀ k, r (f k) = optPtr (hitArray xs k))
    (room : xs.length < 4) :
    ∃ t, ((writeHit f).toRoutine 8).Runs s t 15 s.size ∧
      t.heap = s.heap.insert i (Function.update r (f ⟨xs.length,room⟩) (.ptr w)) ∧
      t.reg 0 = s.reg 0 ∧ t.reg 1 = s.reg 1 := by
  obtain ⟨t,ev,hp,l,r,_⟩ := writeHit_exec cur site lk packed room
  exact ⟨_,(Step.sound _ _ ev).1,hp,l,r⟩

theorem writeEdgeHit_runs {u : IncidentRec} (cur : s.reg 0 = .ptr u.addr)
    (site : s.reg 1 = .ptr w) (lk : s.heap.lookup u.addr = some (incidentRow u))
    (packed : u.hitSites = hitArray xs) (room : xs.length < 4) :
    ∃ t, ((writeHit edgeFields).toRoutine 8).Runs s t 15 s.size ∧
      t.heap = s.heap.insert u.addr (incidentRow {u with hitSites := hitArray (xs++[w])}) := by
  obtain ⟨t,go,eq,_⟩ := writeHit_runs (xs:=xs) (f:=edgeFields) cur site lk
    (by intro k;rw [← packed];fin_cases k <;> rfl) room
  refine ⟨t,go,eq.trans ?_⟩
  congr 1
  funext j
  simp only [incidentRow,packed]
  rcases small room with rfl | ⟨a,rfl⟩ | ⟨a,b,rfl⟩ | ⟨a,b,d,rfl⟩ <;> fin_cases j <;> rfl

theorem writeCutHit_runs {c : Cut} {before tail : Word} (cur : s.reg 0 = .ptr c.addr)
    (site : s.reg 1 = .ptr w) (lk : s.heap.lookup c.addr = some (cutRow c before tail))
    (packed : c.hitSites = hitArray xs) (room : xs.length < 4) :
    ∃ t, ((writeHit cutFields).toRoutine 8).Runs s t 15 s.size ∧
      t.heap = s.heap.insert c.addr (cutRow {c with hitSites := hitArray (xs++[w])} before tail) := by
  obtain ⟨t,go,eq,_⟩ := writeHit_runs (xs:=xs) (f:=cutFields) cur site lk
    (by intro k;rw [← packed];fin_cases k <;> rfl) room
  refine ⟨t,go,eq.trans ?_⟩
  congr 1
  funext j
  simp only [cutRow,packed]
  rcases small room with rfl | ⟨a,rfl⟩ | ⟨a,b,rfl⟩ | ⟨a,b,d,rfl⟩ <;> fin_cases j <;> rfl

end DCH.Unified.Merger.DisjointCore
