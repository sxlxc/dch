module

public import DCH.Hull.ChartGroupNativeEnqueue
public import DCH.Hull.ChartBucketFirstCommand
import Mathlib.Tactic

/-! Allocate a five-word payload on the release list, with an arbitrary disjoint caller frame. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
open PointerMachine HeapFrame Parametric Kinetic IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Slot.Primary (Reg Work Program Text Packed)
open BucketMemory.Native.Historical (Preserves SideAt)
open Sentinels.Symbolic.RecordKeys (Row Key)
open Buckets (Config PairAt)
open scoped Classical

variable {m k frame z : Rows 6} {s t u : Work} {d : JoinDelete.Physical.Directory}
  {H : Rows 9} {mate : ℕ → ℕ} {i j a b : ℕ} {v : Fin 6 → Word} {c : Config} {fb : Row}
  {p r : Point} {ps xs ys : List Point} {w w' : Word} {ids : List ℕ} {xs' : List ℕ}

structure Space (s : Work) (m frame : Rows 6) : Prop where
  heap : s.heap=m ∪ frame
  apart : m.Disjoint frame
  release : Slot.Release m (s.reg 15)

theorem Space.read (q : Space s m frame) (rd : m.lookup i=some v) : s.heap.lookup i=some v := by
  rw [q.heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd),rd]

theorem Space.put (q : Space s m frame) (a : Reg) (w : Word) (ne : a≠15) :
    Space (s.put a w) m frame :=
  ⟨q.heap,q.apart,by simpa [Store.put,ne.symm] using q.release⟩

def fields : Fin 5 → Reg := ![0,1,2,3,4]

def push : Program := .seq 0 (Slot.Primary.one 7) ((Slot.Primary.setPart 7 fields).code 0)


variable {A : Finset ℕ}
open Buckets.PairPage (mask mask_lookup mask_keep)

/-- The writer can read the packed primary, but the output must remain readable
when every row at one of the mutable primary addresses is hidden. -/
structure Buffer (A : Finset ℕ) (s : Work) (m frame : Rows 6) : Prop where
  heap : s.heap=m ∪ frame
  apart : m.Disjoint frame
  release : Slot.Release m (s.reg 15)
  live : A ⊆ m.keys

theorem Buffer.read (q : Buffer A s m frame) (rd : m.lookup i=some v) : s.heap.lookup i=some v := by
  rw [q.heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd),rd]

theorem Buffer.fixed (q : Buffer A s m frame) (rd : (mask m A).lookup i=some v) :
    s.heap.lookup i=some v := q.read (mask_keep _ _ _ _ rd)

theorem Buffer.put (q : Buffer A s m frame) (a : Reg) (w : Word) (ne : a≠15) :
    Buffer A (s.put a w) m frame :=
  ⟨q.heap,q.apart,by simpa [Store.put,ne.symm] using q.release,q.live⟩

theorem restrict (A : Finset ℕ) (ext : Preserves m k) : Preserves (mask m A) (mask k A) := by
  intro i v rd
  rw [mask_lookup] at rd ⊢
  split at rd <;> first | contradiction | exact (ite_eq_right (by assumption)).trans (ext i v rd)

@[simp] theorem mask_nil (m : Rows 6) : mask m ∅=m := by
  apply Finmap.ext_lookup
  intro i
  simp [mask_lookup]

theorem protected_push (s : Work) (space : Buffer A s m frame) :
    ∃t k i row,push.Runs s t 17 (s.size+1) ∧ Buffer A t k frame ∧ Preserves m k ∧
      t.reg 7=.ptr i ∧ (mask k A).lookup i=some row ∧ (∀j : Fin 5,row (Fin.castAdd 1 j)=s.reg (fields j)) ∧
      (∀r,r≠7 → r≠15 → t.reg r=s.reg r) := by
  obtain ⟨u,w,i,run,heap,away,release,free,eq,ptr,keep⟩ :=
    Slot.Primary.one_runs s 7 (by decide) space.heap space.apart space.release
  have live : i∈w := eq.symm ▸ Finmap.mem_insert.mpr (.inl rfl)
  have src : u.reg ∘ fields=s.reg ∘ fields := by
    funext j
    exact keep _ (by fin_cases j <;> decide) (by fin_cases j <;> decide)
  obtain ⟨k,finish,edit,row,rd,good⟩ := Slot.Primary.setPart_runs u 7 fields heap ptr live src
  have ext : Preserves m k := by
    intro a v hit
    have ne : a≠i := fun same => free (same ▸ Finmap.mem_of_lookup_eq_some hit)
    rw [edit.outside a (by simp [ne]),eq,Finmap.lookup_insert_of_ne _ ne,hit]
  have off : i∉A := fun hi => free (space.live hi)
  refine ⟨_,k,i,row,(Routine.seq_runs 0 run finish).mono le_rfl
    (max_le le_rfl run.output_size),⟨rfl,edit.away away,edit.keep release,?_⟩,ext,ptr,?_,good,keep⟩
  · intro l hl
    obtain ⟨z,hit⟩ := Finmap.mem_iff.mp (space.live hl)
    exact Finmap.mem_of_lookup_eq_some (ext _ _ hit)
  · rw [mask_lookup,ite_eq_right off,rd]

theorem push_runs (s : Work) (space : Space s m frame) :
    ∃t k i row,push.Runs s t 17 (s.size+1) ∧ Space t k frame ∧ Preserves m k ∧
      t.reg 7=.ptr i ∧ k.lookup i=some row ∧ (∀j : Fin 5,row (Fin.castAdd 1 j)=s.reg (fields j)) ∧
      (∀r,r≠7 → r≠15 → t.reg r=s.reg r) := by
  obtain ⟨t,k,i,row,run,ok,ext,ptr,rd,keep⟩ := protected_push (A:=∅) s
    ⟨space.heap,space.apart,space.release,Finset.empty_subset _⟩
  rw [mask_nil] at rd
  exact ⟨t,k,i,row,run,⟨ok.heap,ok.apart,ok.release⟩,ext,ptr,rd,keep⟩

theorem preserve (a : Preserves m k) (b : Preserves k z) : Preserves m z :=
  fun i v hit => b i v (a i v hit)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
