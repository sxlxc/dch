module

public import DCH.Unified.Merger.MergerInit.Construct
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Packed

/-- A directory list stores two tagged points per cell. A point column
duplicates its point. A meet occupies two consecutive cells. The only
pointer in a cell is its list link in field 2. -/
structure Cell where
  kind : ℕ
  a : TaggedPoint
  b : TaggedPoint

def column (k : ℕ) : SymX → List Cell
  | .point p => [⟨2*k,p,p⟩]
  | .meet a b c d => [⟨2*k+1,a,b⟩,⟨2*k+1,c,d⟩]

def exit (e : Gaps.Exit) := column 2 e.1 ++ column 3 e.2
def band (b : Gaps.Band) := column 0 b.lo ++ column 1 b.hi ++ b.exits.flatMap exit
def cut (c : SymShortcut) : Cell := ⟨8,c.left,c.right⟩

def row (c : Cell) (w : Word) : Row :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (fun _ => .nil) 2 w) 0 (.scalar c.kind))
    1 (.scalar c.a.pt.1)) 3 (.scalar c.a.pt.2)) 4 (.scalar c.a.tag.code))
    5 (.scalar c.b.pt.1)) 6 (.scalar c.b.pt.2)) 7 (.scalar c.b.tag.code)

inductive Tape : Rows 10 → Word → List Cell → Prop
  | nil : Tape ∅ .nil []
  | cons {h w xs i} (c : Cell) (new : i ∉ h) (tail : Tape h w xs) :
      Tape (h.insert i (row c w)) (.ptr i) (c::xs)

variable {h f : Rows 10} {w : Word} {xs : List Cell} {s t : Mem}

theorem Tape.list (a : Tape h w xs) : Selection.ListHeap 2 h w := by
  induction a with
  | nil => exact .empty _
  | cons _ new _ ih => exact ih.push new (by simp [row])

theorem Tape.size (a : Tape h w xs) : h.keys.card = xs.length := by
  induction a with
  | nil => simp
  | cons _ new _ ih =>
    rw [keys_insert_card_of_notMem _ (fun m => new (Finmap.mem_keys.mp m)),ih,List.length_cons]

theorem Tape.safe (a : Tape h w xs) :
    ∀ i r, h.lookup i = some r → ∀ j k, r j = .ptr k → k ∈ h.keys := by
  induction a with
  | nil => simp
  | @cons h w xs i c new tail ih =>
    intro b r lk j k ptr
    rw [keys_insert_eq];apply Finset.mem_insert_of_mem
    by_cases e : b = i
    · subst b;rw [Finmap.lookup_insert] at lk
      obtain rfl := Option.some.inj lk
      have eq : w = .ptr k := by fin_cases j <;> simp [row] at ptr; exact ptr
      cases tail with
      | nil => contradiction
      | cons => cases eq;rw [keys_insert_eq];simp
    rw [Finmap.lookup_insert_of_ne _ e] at lk
    exact ih b r lk j k ptr

structure Out (f : Rows 10) (s : Mem) (xs : List Cell) : Prop where
  store : ∃ h, s.heap = h ∪ f ∧ h.Disjoint f ∧ Tape h (s.reg 1) xs
  nil : s.reg 8 = .nil

theorem Out.inc (a : Out f s xs) : HeapSub f s.heap := by
  obtain ⟨_,e,d,_⟩ := a.store
  rw [e];exact fun _ _ => under d

theorem Out.keep (a : Out f s xs) (eq : t.heap = s.heap)
    (head : t.reg 1 = s.reg 1) (nil : t.reg 8 = s.reg 8) : Out f t xs :=
  ⟨by rw [eq,head];exact a.store,nil.trans a.nil⟩

theorem Out.push (a : Out f s xs) (c : Cell) {i : ℕ} (new : i ∉ s.heap)
    (eq : t.heap = s.heap.insert i (row c (s.reg 1))) (head : t.reg 1 = .ptr i)
    (nil : t.reg 8 = s.reg 8) : Out f t (c::xs) := by
  obtain ⟨h,e,d,path⟩ := a.store
  rw [e,Finmap.mem_union,not_or] at new
  exact ⟨⟨_,by rw [eq,e,rows_insert_union new.2],rows_disjoint_insert_left d new.2,
    by rw [head];exact .cons c new.1 path⟩,nil.trans a.nil⟩

def push (k : ℕ) : Step 16 10 := .seqList [
  .read 4 0 9,.read 4 1 10,.read 4 2 11,.read 5 0 12,.read 5 1 13,.read 5 2 14,
  .alloc 6,.write 6 2 1,.const k 7,.write 6 0 7,.write 6 1 9,.write 6 3 10,
  .write 6 4 11,.write 6 5 12,.write 6 6 13,.write 6 7 14,.copy 6 1]

structure Keep (s t : Mem) : Prop where
  zero : t.reg 0 = s.reg 0
  two : t.reg 2 = s.reg 2
  three : t.reg 3 = s.reg 3

theorem push_runs (a : Out f s xs) (k : ℕ) {p q : TaggedPoint}
    (x : Machine.point f (s.reg 4) p) (y : Machine.point f (s.reg 5) q) :
    ∃ t, ((push k).toRoutine 8).Runs s t 33 (s.size+1) ∧
      Out f t (⟨k,p,q⟩::xs) ∧ Keep s t := by
  obtain ⟨l,pl,u,lk,h₀,h₁,h₂⟩ := x
  obtain ⟨r,pr,v,rd,k₀,k₁,k₂⟩ := y
  let i := s.heap.keys.sup Nat.succ
  let c : Cell := ⟨k,p,q⟩
  let rgs := (((((s.put 9 (u 0)).put 10 (u 1)).put 11 (u 2)).put 12 (v 0)).put 13 (v 1)).put 14 (v 2)
  let t : Mem := ⟨(((rgs.put 6 (.ptr i)).put 7 (.scalar k)).put 1 (.ptr i)).reg,s.heap.insert i (row c (s.reg 1))⟩
  have fresh : i ∉ s.heap := fresh_notMem_heap _
  have left := a.inc _ _ lk
  have right := a.inc _ _ rd
  have ev : (push k).exec s = some t := by
    simp +decide [push,Step.seqList,Step.exec,Store.put,t,row,c,pl,pr,i,rgs,left,right,h₀,h₁,h₂,k₀,k₁,k₂]
  refine ⟨t,(Step.sound _ _ ev).1,a.push c fresh rfl ?_ ?_,⟨?_,?_,?_⟩⟩
  all_goals simp +decide [t,rgs,Store.put]

end Packed
end DCH.Unified.Merger.MergerInit
