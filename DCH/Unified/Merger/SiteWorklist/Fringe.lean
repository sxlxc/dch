module

public import DCH.Unified.Merger.SiteWorklist.Reopen
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

namespace Inversion
open FingerTree24 (reclaimRoot reclaimHead)
open FingerTree24SplitJoin (endWord Model)

def root (right : Bool) : Fin 32 := if right then 7 else 0
def first (right : Bool) : Fin 32 := if right then 8 else 24
def last (right : Bool) : Fin 32 := if right then 9 else 25

def port (b : Bool) (i : Fin 10) : Fin 32 :=
  if i = reclaimRoot then root b else if i = reclaimHead then first b else ⟨i.val+10,by omega⟩
def ports (b : Bool) : Fin 10 ↪ Fin 32 :=
  ⟨port b,show ∀ i j, port b i = port b j → i = j by cases b <;> decide⟩
def dispose (b : Bool) := RegisterMap.program Splitter.reclaimTreeRoutine (ports b)
def Tree (s : Splitter.Mem) (b : Bool) :=
  Rep (s.reg (root b)) (s.reg (first b)) (s.reg (last b))

variable {s : Splitter.Mem} {es ys : Entries} {p q : ℕ} {a g f : Rows 10} {b : Bool}

theorem fingers (r : Tree s b es p a) :
    s.reg (first b) = s.reg (last b) ↔ es.length ≤ 1 := by
  obtain ⟨xs,m,e,l,h⟩ := r.unpack
  have nd : (xs.map Item.addr).Nodup := by
    rcases m with ⟨_,rfl,_⟩|⟨_,_,_,t,_,rfl,nd,_⟩
    · simp
    exact (List.nodup_append.mp nd).1
  rw [l,h,←Splitter.ClosedTree.size_eq e]
  cases xs with
  | nil => simp [endWord]
  | cons x xs =>
    by_cases emp : xs = []
    · subst xs; simp [endWord]
    obtain ⟨us,y,eq⟩ : ∃ us y, xs = us ++ [y] :=
      ⟨_,_,(List.dropLast_append_getLast emp).symm⟩
    subst xs
    have ne : x.addr ≠ y.addr := by simp at nd;tauto
    simp [endWord,FingerTree24Mut.optPtr,List.getLast?_cons,ne]

theorem dispose_runs (r : Tree s b es p a) (len : es.length ≤ 1)
    (other : Tree s (!b) ys q g) (heap : s.heap = a ∪ f) (sep : a.Disjoint f) :
    ∃ t, (dispose b).Runs s t 55 s.size ∧ t.heap = f ∧ Tree t (!b) ys q g := by
  obtain ⟨xs,m,e,l,_⟩ := r.unpack
  let u := RegisterMap.gather (ports b) s
  have head : u.reg reclaimHead = firstPtr xs := by
    have eq : u.reg reclaimHead = s.reg (first b) := by cases b <;> rfl
    rw [eq];simpa [endWord,firstPtr] using l
  have shape : Splitter.OpenShape (u.reg reclaimRoot) xs p a := by
    rw [show u.reg reclaimRoot = s.reg (root b) from rfl];exact Splitter.Full.shape m
  obtain ⟨v,go,out⟩ := Splitter.reclaimTreeRoutine_runs shape head heap sep
  have run := RegisterMap.runs _ (ports b) s.reg go
  unfold u at run
  rw [RegisterMap.store_gather] at run
  have n := Splitter.ClosedTree.size_eq e
  have size := m.card_le
  let t := RegisterMap.store (ports b) s.reg v
  refine ⟨t,run.mono (by omega) le_rfl,out,?_⟩
  have keep (i) (h : ∀ j, ports b j ≠ i) : t.reg i = s.reg i :=
    RegisterMap.outside _ _ _ h
  unfold Tree
  rw [keep _ (by cases b <;> decide),keep _ (by cases b <;> decide),keep _ (by cases b <;> decide)]
  exact other

end Inversion

end DCH.Unified.Merger.SiteWorklist
