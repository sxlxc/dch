module

public import DCH.Unified.Merger.PhysMergerWindow.Thread
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical

namespace Hull
open DirectLinks (Inside fieldAt at_read)
open Arena (front back Thread)

def storeLink (d : Fin 2) (i j : Fin 16) : Step 16 10 :=
  .ifEq i 8 .skip (.write i (if d = 0 then 8 else 9) j)

def stitch : Step 16 10 := .seq (storeLink 1 10 11) (storeLink 0 11 10)
def advance : Step 16 10 := .seq (.copy 11 10) (.read 11 9 11)
def body : CertRefine.Program := .seq 8 (stitch.toRoutine 8) (advance.toRoutine 8)
def loop : CertRefine.Program := repeatWhileNeq 11 8 8 body
def finish : Step 16 10 := .seq (.copy 12 11) stitch
def splice : CertRefine.Program := .seq 8 loop (finish.toRoutine 8)

variable {s : Mem} {h f : Rows 10} {xs ys : List ℕ} {l r z : Word}

private theorem storeLink_exec (d : Fin 2) (i j : Fin 16)
    (heap : s.heap = h ∪ f) (nil : s.reg 8 = .nil)
    (cur : s.reg i = l) (dst : s.reg j = r) (live : Inside h l) :
    (storeLink d i j).exec s = some ⟨s.reg,touch h l d r ∪ f⟩ := by
  rcases live with rfl|⟨k,m,rfl⟩
  · simp [storeLink,Step.exec,nil,cur,touch,← heap]
  obtain ⟨v,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
  have rd : s.heap.lookup k = some v := by rw [heap,Finmap.lookup_union_left m,lk]
  simp [storeLink,Step.exec,nil,cur,dst,rd,touch,Link.putField,lk]
  rw [heap,Finmap.insert_union]

theorem stitch_runs (heap : s.heap = h ∪ f) (dis : h.Disjoint f)
    (nil : s.reg 8 = .nil) (prev : s.reg 10 = back xs .nil) (cur : s.reg 11 = front ys .nil)
    (left : Thread (links h) .nil xs l) (right : Thread (links h) r ys z)
    (nd : (xs ++ ys).Nodup) (alive : ∀ i ∈ xs ++ ys, i ∈ h)
    (endp : front ys z = front ys .nil) :
    ∃ t g, (stitch.toRoutine 8).Runs s t 5 s.size ∧ t.reg = s.reg ∧
      t.heap = g ∪ f ∧ g.Disjoint f ∧ Edit h g (xs ++ ys) ∧
      Thread (links g) .nil (xs ++ ys) z := by
  have fst : Inside h (back xs .nil) := by
    cases e : back xs .nil with
    | nil => exact .inl rfl
    | ptr i => exact .inr ⟨i,alive i (List.mem_append_left _ (Arena.back_mem e.symm)),rfl⟩
    | scalar => unfold back at e; cases e' : xs.getLast? <;> simp [e'] at e
  have snd : Inside h (front ys .nil) := by
    cases ys with
    | nil => exact .inl rfl
    | cons i ys => exact .inr ⟨i,alive i (List.mem_append_right _ List.mem_cons_self),rfl⟩
  obtain ⟨edit,thread⟩ := glued left right nd fst snd endp
  let v := touch h (back xs .nil) 1 (front ys .nil)
  let u : Mem := ⟨s.reg,v ∪ f⟩
  let g := touch v (front ys .nil) 0 (back xs .nil)
  have mid : Inside v (front ys .nil) := by
    have keys : v.keys = h.keys := (touch_spec (r:=front ys .nil) (d:=1)
      (xs:=xs) fst (fun _ e => Arena.back_mem e)).1.keys
    unfold Inside;rw [keys];exact snd
  have a : (storeLink 1 10 11).exec s = some u := storeLink_exec _ _ _ heap nil prev cur fst
  have b : (storeLink 0 11 10).exec u = some ⟨s.reg,g ∪ f⟩ :=
    storeLink_exec _ _ _ (f:=f) (s:=u) rfl nil cur prev mid
  have ev : stitch.exec s = some ⟨s.reg,g ∪ f⟩ := by rw [stitch,Step.exec,a];exact b
  exact ⟨_,g,(Step.sound _ _ ev).1,rfl,rfl,edit.sep dis,edit,thread⟩

theorem advance_runs {i : ℕ} (heap : s.heap = h ∪ f) (m : i ∈ h)
    (next : fieldAt h i 9 = z) (cur : s.reg 11 = .ptr i) :
    (advance.toRoutine 8).Runs s ((s.put 10 (.ptr i)).put 11 z) 3 s.size := by
  obtain ⟨v,lk⟩ := Finmap.mem_iff.mp m
  have rd : s.heap.lookup i = some v := by rw [heap,Finmap.lookup_union_left m,lk]
  rw [at_read lk] at next
  exact (Step.sound _ _ (by simp +decide [advance,Step.exec,cur,Store.put,rd,next])).1

end Hull

end DCH.Unified.Merger.PhysMergerWindow
