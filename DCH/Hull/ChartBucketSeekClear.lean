module

public import DCH.Hull.ChartBucketSeekCompare
import Mathlib.Tactic

/-! Reclaim the temporary path, including its top continuation.
This restores the exact original heap on an endpoint hit. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves)
open Registry.Native (fresh fresh_free)
open scoped Classical

theorem outside (h a : Rows 6) (ids : List ℕ) (kept : Preserves a h) (rows : ids.toFinset=h.keys\a.keys) :
    Arena.clearedRows h ids=a := by
  apply Finmap.ext_lookup
  intro i
  simp only [Arena.clearedRows_lookup,←List.mem_toFinset,rows,Finset.mem_sdiff]
  by_cases mem : i∈a
  · have key := Finmap.mem_keys.mpr mem
    have seen := Finmap.lookup_isSome.mpr mem
    obtain ⟨r,rd⟩ := Option.isSome_iff_exists.mp seen
    simp only [key,not_true_eq_false,and_false,↓reduceIte]
    exact (kept _ _ rd).trans rd.symm
  · rw [Finmap.lookup_eq_none.mpr mem]
    split
    · rfl
    · rename_i miss
      exact Finmap.lookup_eq_none.mpr fun p => miss ⟨Finmap.mem_keys.mpr p,fun q => mem (Finmap.mem_keys.mp q)⟩

def clear : Prog := .seq null_ (Arena.sweep width 4) (Arena.freePtr (pin 23))
def clearFull : FullProg := RegisterMap.program clear ports

variable {c : Config} {k : ℕ} {fb : Row} {i : ℕ} {t : Sentinels.Symbolic.Tree (k+1)} {x : Leaf}

theorem clear_runs {s u : Mem} (done : Reached c fb k t x i s u) (v : Mem)
    (heap : v.heap=u.heap) (head : v.reg phead=u.reg phead) (zero : v.reg null_=u.reg null_)
    (save : v.reg (pin 23)=u.reg (pin 23)) :
    ∃w,clear.Runs v w (4*count c x (k+1) t+3) v.size ∧ w.heap=s.heap := by
  obtain ⟨a,_,ids,initial,path⟩ := done.path
  have active : Arena.Managed (F:=4) v.heap ids := heap.symm ▸ path.managed
  obtain ⟨b,first,rows,_,_,kept⟩ := active.sweep (head.trans path.head) (zero.trans path.null)
  have before : b.heap=a.heap := by rw [rows,heap,outside _ _ ids path.kept path.rows]
  have arg : b.reg (pin 23)=.ptr (fresh s.heap) :=
    (kept (PageKeyMachine.port 23)).trans (save.trans (path.saved.trans initial.save))
  have live : fresh s.heap∈b.heap := by rw [before,initial.heap];simp
  have second := Arena.freePtr_runs b _ arg live
  have len : ids.length=count c x (k+1) t := path.count
  rw [len] at first
  refine ⟨_,(Routine.seq_runs null_ first second).mono (by omega) (max_le le_rfl first.output_size),?_⟩
  change b.heap.erase (fresh s.heap)=s.heap
  rw [before,initial.heap]
  apply Finmap.ext_lookup
  intro j
  by_cases eq : j=fresh s.heap
  · subst j;rw [Finmap.lookup_erase,Finmap.lookup_eq_none.mpr (fresh_free s.heap)]
  · rw [Finmap.lookup_erase_ne eq,Finmap.lookup_insert_of_ne _ eq]

theorem clearFull_runs {s v : Full} (done : Decided c fb k t x i s v) :
    ∃w,clearFull.Runs v w (4*count c x (k+1) t+3) v.size ∧ w.heap=s.heap := by
  obtain ⟨u,path,heap,reg,head,zero⟩ := done.trace
  obtain ⟨w,call,h⟩ := clear_runs path (RegisterMap.gather ports v) heap head zero (reg 23 (by decide))
  have full := RegisterMap.runs clear ports v.reg call
  rw [RegisterMap.store_gather] at full
  exact ⟨_,full,h⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek
