module

public import DCH.Hull.ChartBucketCarryLayout
import Mathlib.Tactic

/-! Obtain the concrete higher-level return path from the actual
successful descent. The stack rows allocated by that descent are
separate from every pre-existing ancestor and every retiring arena. -/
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

open FingerTree.Code.Flow
open HierarchySeekMachine.Headers (Chain)
local notation "port" => NavigationRoute.port

theorem safe_trace {M : PointerMachine} {s t : M.State} {k p a}
    (run : Trace M s t k p) (old : Anchor.Safe a s) : Anchor.Safe a t := by
  induction run with
  | refl => exact old
  | step op _ ih => exact ih (Anchor.step old op)
  | weaken _ _ _ ih => exact ih old

theorem safe_call {P : Routine R F} {s t : PointerMachine.Store R F} {k p a}
    (run : P.Runs s t k p) (reg : Anchor.Free a s.reg) (held_ : Anchor.Held a s.heap) :
    Anchor.Free a t.reg ∧ Anchor.Held a t.heap := by
  obtain ⟨_,_,tr⟩ := run
  have out := safe_trace tr ⟨reg,held_⟩
  exact ⟨out.reg,out.heap⟩

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf}
    {q q' source h : Rows 6} {k i marker : ℕ} {t : Tier (k+1)}
    {m b : Fleet} {s v : Full} {u : Split.Log.Mem} {e : Fin 16→Word}

theorem chain (entry : Entered c epoch fb q m k t x i s v post b q')
    (back : Returned c x k t (take v e) u) :
    Chain (Locate.addr c) (Arena.project v.heap) (Insert.insert (Registry.Native.fresh s.heap) s.heap.keys)
      (u.reg 28) (frames c x (k+1) t) := by
  obtain ⟨w,_,found,made⟩ := entry.steps
  obtain ⟨_,_,top⟩ := back.stack
  have reg : u.reg 28=v.reg (port 28) :=
    (top.keep 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (take_reg v e 28)
  have saved : v.reg (port 28)=w.reg (port 28) := made.saved 28 (by decide) (by decide)
  rw [reg,saved]
  exact found.headers.mono (NavigationSpliceRepack.projected made.before)

structure Recovered (c post : Config) (epoch : Epoch) (fb : Row) (x : Leaf) (k : ℕ)
    (t : Tier (k+1)) (marker : ℕ) (u : Split.Log.Mem) : Prop where
  rows : ∃a r j tail localHeap suspended journal,
    Anchor.Together localHeap suspended u.heap ∧ Anchor.Held marker localHeap ∧
    Prepared c post epoch fb x (bottom c x k t) (order c x (k+1) t) a r ⟨u.reg,localHeap⟩ ∧
    Trail c fb journal x epoch.tree.fresh marker 1 (bottom c x k t) j a.descriptor tail suspended (k+1) t ∧
    Header u.heap (u.reg 28) (c.page (bottom c x k t).1) (bottom c x k t).2.arity tail ∧
    Kept (Arena.project journal) (Arena.project (a.kept (c.page (bottom c x k t).1) localHeap))

theorem recover (entry : Entered c epoch fb q m k t x i s v post b q')
    (back : Returned c x k t (take v e) u) (unused : ¬c.active (epoch.tree.fresh+1))
    (prior_ : Preserves source q)
    (input : BucketMemory.Native.Historical.SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (access : Accessible c fb source epoch.tree.fresh h x k t)
    (origin : Preserves h s.heap) (young : ∀i∈h.keys,i<marker) (alive : Anchor.Held marker v.heap) :
    Recovered c post epoch fb x k t marker u := by
  obtain ⟨base,f,a,j,fs,layout,table,record,layers⟩ := access
  have older : Preserves h v.heap := fun i row rd => entry.preserved _ _ (origin i row rd)
  obtain ⟨sep,before,same⟩ := reacquire layout older
  have priorBase : Preserves base s.heap := fun i row rd => origin _ _ (subset layout i row rd)
  have still (i) (absent : i∉s.heap.keys) : (excluding f v.heap).lookup i=v.heap.lookup i :=
    same _ (fun mem => absent (Payload.kept origin mem))
  obtain ⟨r,prep⟩ := assemble_in entry back unused prior_ input table priorBase before (subset sep) still
  have high (i) (hi : i∈f.keys) : i<marker := young i (layout.external hi)
  have avoid : Unlinked marker f := fun _ _ rd => alive.free _ _ (sep.callerRow _ _ rd)
  have away : marker∉f.keys := fun mem => (high _ mem).false
  have kept : Anchor.Held marker (excluding f v.heap) := by
    refine ⟨?_,fun i row rd => alive.free _ _ (subset sep i row rd)⟩
    obtain ⟨row,hit⟩ := Finmap.mem_iff.mp alive.live
    exact Finmap.mem_of_lookup_eq_some ((exclude away).trans hit)
  have material := chain entry back
  rw [record] at material
  let journal := excluding s.heap v.heap
  have heap : u.heap=v.heap := back.heap
  generalize cur : u.reg 28=w at material
  cases material with
  | cons free rd tail =>
    obtain ⟨row,hit,eq⟩ := LeafPage.Numeric.physical rd
    have path := trail (journal:=journal) layers high avoid tail (fun i absent j read =>
      (exclude (fun mem => absent (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem mem)))).trans read)
    refine ⟨a,r,j,_,excluding f v.heap,f,journal,heap.symm ▸ sep,kept,prep,path,
      ⟨_,row,cur,heap.symm ▸ hit,congrFun eq 0,congrFun eq 1,congrFun eq 3⟩,?_⟩
    apply NavigationSpliceRepack.projected
    intro i row lookup
    have missing : i∉s.heap.keys := by
      have mem : i∈journal.keys := Finmap.mem_of_lookup_eq_some lookup
      rw [show journal=excluding s.heap v.heap from rfl,excluding,Arena.clearedRows_keys,
        Finset.toList_toFinset] at mem
      exact (Finset.mem_sdiff.mp mem).2
    have clear : i∉a.mask (c.page (bottom c x k t).1) :=
      fun mem => missing (Payload.kept priorBase (table.live _ mem))
    rw [a.outside _ _ clear,still i missing]
    exact NavigationSpliceRepack.localKept _ _ i row lookup

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry
