module

public import DCH.Hull.ChartBucketCarryRelease
import Mathlib.Tactic

/-! Reserve a barrier before the search and release it on both
branches. The call uses the actual root, sidecar, query and degree
ports. Its only initial path information is the old page layout. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open PageEditMachine (Ref Kept)
open NavigationBuildMachine (Bounds)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open NavigationRepairFocus (prior following)
open NavigationPublishSplit (available Published)
open BucketMemory.Native.Historical (Preserves)
open scoped Classical

open Registry.Native (fresh fresh_free)
open BucketMemory.Native.Historical (SideAt)
local notation "p" => NavigationRoute.port

abbrev Machine := PointerMachine.Store (size+1) 6
abbrev Command := Routine (size+1) 6
def hidden : Fin (size+1) := Fin.natAdd size 0
def reserve : Command := Arena.blankPtr (R:=PageKeyMachine.Width+62) (F:=4) hidden
def release : Command := Arena.freePtr (R:=PageKeyMachine.Width+62) (F:=4) hidden
def execute : Command := .seq hidden reserve (.seq hidden (program.bank 1) release)
def guarded (s : Full) : Full := ⟨s.reg,s.heap.insert (fresh s.heap) (fun _ => .nil)⟩
def last (a : ℕ) (_ : Fin 1) := Word.ptr a
def logPort := Fin.castAdd 1 (assign 57)

theorem reserve_runs (s : Full) (e : Fin 16→Word) (w : Fin 2→Word) (a : Fin 1→Word) :
    reserve.Runs ((bank s e w).extend a)
      ((bank (guarded s) e w).extend (last (fresh s.heap))) 1 (s.size+1) := by
  have step := Arena.blankPtr_runs (R:=PageKeyMachine.Width+62) (F:=4) ((bank s e w).extend a) hidden
  have update : Function.update ((bank s e w).extend a).reg hidden (.ptr (fresh s.heap))=
      ((bank (guarded s) e w).extend (last (fresh s.heap))).reg := by
    funext j
    refine Fin.addCases (m:=size) (n:=1) ?_ ?_ j
    · intro i
      have ne : Fin.castAdd 1 i≠hidden := by
        intro eq
        have val := congrArg Fin.val eq
        change i.val=size+0 at val
        omega
      rw [Function.update_of_ne ne]
      simp only [Store.extend,Fin.addCases_left];rfl
    · intro i
      obtain rfl : i=0 := Subsingleton.elim ..
      rw [show Fin.natAdd size (0 : Fin 1)=hidden from rfl,Function.update_self]
      simp only [hidden,Store.extend,Fin.addCases_right];rfl
  rw [←show PointerMachine.Store.mk _ _=((bank (guarded s) e w).extend (last (fresh s.heap))) from
    congrArg₂ PointerMachine.Store.mk update rfl]
  exact step

theorem guarded_preserves (s : Full) : Preserves s.heap (guarded s).heap := by
  intro i row hit
  have ne : i≠fresh s.heap := fun eq => fresh_free s.heap (eq ▸ Finmap.mem_of_lookup_eq_some hit)
  exact (Finmap.lookup_insert_of_ne _ ne).trans hit

theorem guarded_held {s : Full} (safe : Unlinked (fresh s.heap) s.heap) :
    Anchor.Held (fresh s.heap) (guarded s).heap := by
  constructor
  · simp [guarded,Finmap.mem_keys]
  intro i row hit
  by_cases same : i=fresh s.heap
  · subst i
    simp [guarded] at hit
    subst row;intro j;simp
  rw [guarded,Finmap.lookup_insert_of_ne _ same] at hit
  exact safe _ _ hit

theorem unguarded (s : Full) : (guarded s).heap.erase (fresh s.heap)=s.heap := by
  apply Finmap.ext_lookup
  intro j
  by_cases eq : j=fresh s.heap
  · subst j;rw [Finmap.lookup_erase,Finmap.lookup_eq_none.mpr (fresh_free s.heap)]
  · simp only [guarded,Finmap.lookup_erase_ne eq,Finmap.lookup_insert_of_ne _ eq]

theorem last_port (v : Wide) (a : ℕ) : (v.extend (last a)).reg hidden=.ptr a := by
  simp only [hidden,Store.extend,Fin.addCases_right];rfl

theorem release_runs (v : Wide) (a : ℕ) (live : Anchor.Held a v.heap) :
    release.Runs (v.extend (last a)) ⟨(v.extend (last a)).reg,v.heap.erase a⟩ 1 v.size :=
  Arena.freePtr_runs (R:=PageKeyMachine.Width+62) (F:=4) _ _ (last_port v a) live.live

theorem barrier_runs (s : Full) (e : Fin 16→Word) (w : Fin 2→Word) (a : Fin 1→Word)
    {v : Wide} {time peak : ℕ}
    (run : program.Runs (bank (guarded s) e w) v time peak)
    (live : Anchor.Held (fresh s.heap) v.heap) :
    ∃dst,execute.Runs ((bank s e w).extend a) dst (time+4) (max (s.size+1) peak) ∧
      dst.heap=v.heap.erase (fresh s.heap) ∧ dst.reg logPort=v.reg (assign 57) := by
  have first := reserve_runs s e w a
  have call := program.bank_runs (last (fresh s.heap)) run
  have end_ := release_runs v _ live
  have seq := Routine.seq_runs hidden first (Routine.seq_runs hidden call end_)
  have bound := run.output_size
  refine ⟨_,seq.mono (by omega) (by omega),rfl,?_⟩
  change (v.extend (last (fresh s.heap))).reg (Fin.castAdd 1 (assign 57))=_
  simp only [Store.extend,Fin.addCases_left]

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry
