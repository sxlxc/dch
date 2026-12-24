module
public import DCH.Unified.Merger.DisjointCoreCreate.BackSeek
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open SymbolicCreate Bridge Archive Anchors
namespace Back

def init (j : Fin 10) : Micro := .seqList [.read 1 j 5,.copy 5 6,.clear 4]
def find (j : Fin 10) : TieBookWrapper.Code := .seq 8 ((init j).toRoutine 8) seek

variable {s : Mem} {p q : Loc} {x : Data} {d : Bool} {h : Heap}

theorem find_runs {r : Row} {i a n : ℕ} {j : Fin 10} (cur : s.reg 1 = .ptr i)
    (lk : s.heap.lookup i = some r) (field : r j = .ptr a) (tag : TaggedPointRow s.heap a p.point)
    (path : Reaches s.heap p (s.reg 0) n) :
    ∃ t, (find j).Runs s t (28*n+35) s.size ∧ t.heap = s.heap ∧
      t.reg 1 = s.reg 1 ∧ t.reg 2 = s.reg 2 ∧ t.reg 3 = s.reg 3 ∧ t.reg 8 = .ptr p.addr := by
  let u := ((s.put 5 (.ptr a)).put 6 (.ptr a)).put 4 .nil
  have ev : (init j).exec s = some u := by
    simp +decide [init,Step.seqList,Step.exec,u,Store.put,lk,field,cur]
  have h : u.reg 0 = s.reg 0 := rfl
  obtain ⟨t,go,f,hit⟩ := seek_runs (s:=u) (by rw [h];exact path : Reaches u.heap p (u.reg 0) n)
    (show u.reg 5 = .ptr a by rfl) tag rfl (by simp +decide [u,Store.put])
  exact ⟨_,(Routine.seq_runs 8 (Step.sound _ _ ev).1 go).mono (by change 5+1+_ ≤ _;omega)
    (max_le le_rfl le_rfl),f.heap,f.keep 1 (by decide) (by decide),f.keep 2 (by decide) (by decide),
    f.keep 3 (by decide) (by decide),hit⟩

def Link (h : Heap) (p q : Loc) := (∃ r, h.lookup p.addr = some r ∧ r 1 = .ptr q.addr) ∧
  (∃ r, h.lookup q.addr = some r ∧ r 3 = .ptr p.addr)

theorem link (lane_ : Lane x h d) (pair : Consecutive (x.lane d) p q) : Link h p q := by
  obtain ⟨xs,ys,eq⟩ := pair
  have lt : xs.length < (x.lane d).length := by simp [eq]
  have pos : (x.lane d)[xs.length] = p := by simp [eq]
  obtain ⟨_,_,_,_,_,_,rd⟩ := lane_.cells _ lt
  rw [pos] at rd
  have n : next ((x.lane d).map Loc.addr) xs.length = .ptr q.addr := by
    simp [next,eq,optPtr]
  have e : x.lane d = (xs++[p])++q::ys := by simp [eq]
  obtain ⟨⟨_,lk,_,pr⟩,_⟩ := Payload.source_at lane_ e
  exact ⟨⟨_,rd,n⟩,_,lk,pr.trans (by simp [Payload.last,optPtr])⟩

def Output (s : Mem) (a : EndSpec) (stop left : Loc) (right : Word) :=
  s.reg 0 = .ptr left.addr ∧ s.reg 2 = right ∧ s.reg 1 = .ptr a.vertex.addr ∧
  s.reg 3 = .ptr a.a.addr ∧ s.reg 4 = .ptr a.b.addr ∧ s.reg 5 = .ptr stop.addr ∧
  s.reg 6 = .scalar a.kind.code ∧ s.reg 10 = optPtr (a.hitA.map Loc.cache) ∧
  s.reg 11 = optPtr (a.hitB.map Loc.cache)

end Back
end DCH.Unified.Merger.DisjointCoreCreate
