module

public import DCH.Unified.Merger.GuardWindow.Double
public import DCH.Unified.Merger.MergerBands.Records
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

namespace Views
open SymbolicCreate

/-- A reverse thread through the archived shortcut records. Fields 7
and 8 name their symbolic bounds. Field 9 is the previous guard. -/
inductive Source (h : Rows 10) : Word → List SymCutGuard → Prop
  | nil : Source h .nil []
  | snoc {i row l r} {g : SymCutGuard} {gs} (lk : h.lookup i = some row)
      (cut : SymShortcutRow h i g.cut) (lo : row 7 = .ptr l) (hi : row 8 = .ptr r)
      (left : SymXRow h l g.lo) (right : SymXRow h r g.hi)
      (tail : Source h (row 9) gs) : Source h (.ptr i) (gs ++ [g])

def push : Step 16 10 := .seqList [
  .read 0 7 2,.read 0 8 3,.read 0 9 4,.alloc 5,.write 5 0 0,.write 5 1 2,
  .write 5 2 3,.write 5 3 6,.copy 5 6,.copy 4 0]
def loop : CertRefine.Program := repeatWhileNeq 0 8 8 (push.toRoutine 8)

variable {base h f : Rows 10} {s : Mem} {ads : List ℕ} {gs acc : List SymCutGuard} {w : Word}

theorem extend {i : ℕ} {v : CertRefine.Row} (cells : GuardCells base h gs ads)
    (fresh : i ∉ h) : GuardCells base (h.insert i v) gs ads := by
  induction gs generalizing ads with
  | nil => cases ads <;> exact cells
  | cons g gs ih =>
    cases ads with
    | nil => contradiction
    | cons j js =>
      obtain ⟨⟨r,c,l,k,lk,rest⟩,tail⟩ := cells
      exact ⟨⟨r,c,l,k,(Finmap.lookup_insert_of_ne _ (show j ≠ i by
        rintro rfl;exact fresh (Finmap.mem_of_lookup_eq_some lk))).trans lk,rest⟩,ih tail⟩

structure Chain (base h : Rows 10) (w : Word) (gs : List SymCutGuard) : Prop where
  data : ∃ ads, h.keys = ads.toFinset ∧ ads.Nodup ∧ ads.length = gs.length ∧
    w = Arena.front ads .nil ∧ GuardCells base h gs ads

theorem loop_runs (src : Source base w gs) (inc : Seed.Contains base f)
    (heap : s.heap = h ∪ f) (sep : h.Disjoint f) (old : Chain base h (s.reg 6) acc)
    (cur : s.reg 0 = w) (nil : s.reg 8 = .nil) :
    ∃ t k, loop.Runs s t (21*gs.length+1) (s.size+gs.length) ∧
      t.heap = k ∪ f ∧ k.Disjoint f ∧ Chain base k (t.reg 6) (gs++acc) := by
  induction src generalizing h s acc with
  | nil => exact ⟨s,h,whileNeq_done (cur.trans nil.symm),heap,sep,old⟩
  | @snoc i row l r g gs lk cut lo hi left right tail ih =>
    let j := s.heap.keys.sup Nat.succ
    let v := Function.update (Function.update (Function.update (Function.update
      (fun _ : Fin 10 => Word.nil) 0 (.ptr i)) 1 (.ptr l)) 2 (.ptr r)) 3 (s.reg 6)
    let u : Mem := ⟨((((((s.put 2 (.ptr l)).put 3 (.ptr r)).put 4 (row 9)).put
      5 (.ptr j)).put 6 (.ptr j)).put 0 (row 9)).reg,s.heap.insert j v⟩
    have rd : s.heap.lookup i = some row := by rw [heap];exact under sep (inc _ _ lk)
    have ev : push.exec s = some u := by
      simp +decide [push,Step.seqList,Step.exec,cur,rd,lo,hi,Store.put,u,j,v]
    have fresh : j ∉ s.heap := fresh_notMem_heap _
    rw [heap,Finmap.mem_union,not_or] at fresh
    obtain ⟨⟨as_,keys,nd,len,ptr,cells⟩⟩ := old
    have new : Chain base (h.insert j v) (u.reg 6) (g::acc) := by
      refine ⟨j::as_,by rw [keys_insert_eq,keys,List.toFinset_cons],
        List.nodup_cons.mpr ⟨fun m => fresh.1 (Finmap.mem_keys.mp
          (keys.symm ▸ List.mem_toFinset.mpr m)),nd⟩,by simp [len],
        by simp +decide [u,Store.put,Arena.front],
        ⟨v,i,l,r,Finmap.lookup_insert _,?_,?_,?_,?_,cut,left,right⟩,extend cells fresh.1⟩
      all_goals simp +decide [v,ptr]
    have go : (push.toRoutine 8).Runs s u 19 (s.size+1) := (Step.sound _ _ ev).1
    have eq : u.heap = h.insert j v ∪ f := by
      change s.heap.insert j v = _;rw [heap,rows_insert_union fresh.2]
    obtain ⟨t,k,run,out,dis,done⟩ := ih eq (rows_disjoint_insert_left sep fresh.2)
      new (by simp [u,Store.put]) (by simp +decide [u,Store.put,nil])
    have ne : s.reg 0 ≠ s.reg 8 := by simp [cur,nil]
    have le := go.output_size
    exact ⟨t,k,(whileNeq_step ne go run).mono (by simp;omega) (by simp;omega),out,dis,
      by simpa using done⟩

end Views

end DCH.Unified.Merger.GuardWindowBridge
