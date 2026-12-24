module

public import DCH.Parametric.NavigationCommit
public import DCH.Parametric.NavigationCanonical
import Mathlib.Tactic

/-! Pack a changed resident's ordinary binary directory directly from
a physical stream of child descriptors. An independent allocation arena
owns both the directory and the transient packing records. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationPacking
open PointerMachine HeapFrame Arena BTree BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open PageEditMachine (Ref Kept)
open PagePackMachine (Forest)
open scoped Classical

abbrev Mem := Arena.Mem 20 4
def guard := blankPtr (R:=16) (F:=2) 19
def logical : Routine 20 4 := .seq 0 guard PagePackMachine.pack
def program := Arena.program logical

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem grows : ∀pc,AllocationPhase.allowed true (logical.code pc) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem pack_grows : ∀pc,AllocationPhase.allowed true (PagePackMachine.pack.code pc) := by decide

theorem pack_runs {α : Type} (addr : α→ℕ) (s : Mem) (fallback : RecordKeys.Item α) (xs : List (RecordKeys.Item α))
    (arity : ℕ) (protected_ : List ℕ) {i w} (live : protected_.toFinset⊆s.heap.keys)
    (fb : Ref addr (Arena.clearedRows (Arena.project s.heap) protected_) (.tip fallback) i)
    (stream : Forest addr (Arena.clearedRows (Arena.project s.heap) protected_) w (xs.map RecordKeys.Page.tip))
    (ptr : s.reg (port (17 : Fin 20))=w) (whenEmpty : xs=[] → s.reg (port (14 : Fin 20))=.ptr i)
    (blank : s.reg (head 20)=.nil) (zero : s.reg (null 20)=.nil) :
    ∃ u rows desc,program.Runs s u (18*(600*xs.length+14)) (s.size+1+12*xs.length) ∧
      u.reg (port (0 : Fin 20))=.ptr desc ∧ Ref addr (Arena.clearedRows (Arena.project u.heap) protected_)
        (RecordKeys.Store.pack fallback xs arity).ret.dir desc ∧ Managed u.heap rows ∧
      rows.toFinset=u.heap.keys\s.heap.keys ∧ u.reg (head 20)=front rows .nil ∧
      (∀j r,s.heap.lookup j=some r → u.heap.lookup j=some r) ∧ u.size≤s.size+1+12*xs.length := by
  let a := NavigationArena.viewState s
  let g := a.heap.keys.sup Nat.succ
  let b : PagePackMachine.Mem := ⟨Function.update a.reg 19 (.ptr g),a.heap.insert g (fun _=>.nil)⟩
  have gt {j} (m : j∈a.heap.keys) : j<g := Finset.le_sup (f:=Nat.succ) m
  have fresh : g∉a.heap.keys := fun m => Nat.lt_irrefl _ (gt m)
  have ah : a.heap.keys=s.heap.keys := Arena.project_keys _
  have bk : b.heap.keys=insert g a.heap.keys := by ext j;simp [b,Finmap.mem_keys]
  have pad : b.size=a.size+1 := by change b.heap.keys.card=a.heap.keys.card+1;rw [bk,Finset.card_insert_of_notMem fresh]
  have keep : Kept a.heap b.heap := fun j _ h => (Finmap.lookup_insert_of_ne _ (gt (Finmap.mem_of_lookup_eq_some h)).ne).trans h
  have pre : Kept (Arena.clearedRows a.heap protected_) (Arena.clearedRows b.heap protected_) := by
    intro j r rd;rw [Arena.clearedRows_lookup] at rd ⊢;split at rd <;> rename_i mem
    · contradiction
    · rw [ite_eq_right mem];exact keep _ _ rd
  let local_ := NavigationFrame.hide b protected_
  have live_a : protected_.toFinset⊆a.heap.keys := ah ▸ live
  have live_b : protected_.toFinset⊆b.heap.keys := bk ▸ (live_a.trans (Finset.subset_insert ..))
  have high (j) (mem : j∈protected_) : ∃k∈b.heap.keys,k∉protected_ ∧ j<k :=
    ⟨g,bk ▸ Finset.mem_insert_self ..,fun bad => fresh (live_a (List.mem_toFinset.mpr bad)),gt (live_a (List.mem_toFinset.mpr mem))⟩
  obtain ⟨m,d,packed,ret,rep,kept,size⟩ := PagePackMachine.store_pack_runs addr local_ fallback xs arity
    (fb.mono pre) (stream.mono pre) ptr whenEmpty
  obtain ⟨v,run,regs,clean,others,sz⟩ := NavigationFrame.runs_region PagePackMachine.pack b protected_ pack_grows live_b high packed
  have lc : local_.size+protected_.toFinset.card=b.size := by
    change (Arena.clearedRows b.heap protected_).keys.card+_=b.heap.keys.card
    rw [NavigationProtectedRefresh.cleared_keys,Finset.card_sdiff_of_subset live_b]
    have := Finset.card_le_card live_b;omega
  have full : logical.Runs a v (600*xs.length+14) (a.size+1+12*xs.length) := by
    exact (Routine.seq_runs 0 (blankPtr_runs (R:=16) (F:=2) a 19) run).mono (by omega) (by omega)
  obtain ⟨u,rows,done_,proj,owned,keys,published,_,meta_⟩ := NavigationArena.track_runs logical grows s blank zero full
  have eq : Arena.project u.heap=v.heap := congrArg PointerMachine.Store.heap proj
  have kept_ : Kept a.heap v.heap := by
    intro j r before
    have rd := keep _ _ before
    by_cases inside : j∈protected_
    · exact (others _ inside).trans rd
    · have here : local_.heap.lookup j=some r := by
        change (Arena.clearedRows b.heap protected_).lookup j=_;rw [Arena.clearedRows_lookup,ite_eq_right inside,rd]
      have after_ := kept j r here
      rw [←clean,Arena.clearedRows_lookup,ite_eq_right inside] at after_;exact after_
  have reg : u.reg (port (0 : Fin 20))=m.reg 0 := (congrArg (fun z : PagePackMachine.Mem => z.reg 0) proj).trans (congrFun regs 0)
  have before : a.size=s.size := congrArg Finset.card ah
  have after_ : u.size=v.size := by simpa only [PointerMachine.Store.size,Arena.project_keys] using congrArg Finset.card (congrArg Finmap.keys eq)
  refine ⟨u,rows,d,done_.mono le_rfl (by omega),reg.trans ret,?_,owned,keys,published,NavigationProtectedRefresh.physical_rows (eq ▸ kept_) meta_,?_⟩
  · rw [eq,clean];exact rep
  · omega

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationPacking
