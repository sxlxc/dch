module

public import DCH.Hull.ChartSlotWireResident
public import DCH.Merger.Machine.CreateGapFrame
import Mathlib.Tactic

/-! Recover the full two-source creation invariant on the actual heap after wiring. Both private source tables survive, including the links of every hidden handle. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical (Extends)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (setField set_keys set_read Thread)
open scoped Classical


variable {H K J : Rows 9} {s t u : Machine} {L R A B X Y Z : List Vertex}
  {x y : Vertex} {d : JoinDelete.Physical.Directory} {i j k n : ℕ} {side : Bool}

open Merger.Physical (Cell)
open Merger.Physical.SharedHandle.Creation (footprint)
variable {S T : Finset Point} {l r child leaf root dir : ℕ}

theorem retained_ready {I : Merger.Inputs} (cache : JoinFork.Cache H J I dir Y)
    (edit : Scanned J K Z) (fixed : ∀i∈cache.rows,K.lookup i=J.lookup i)
    (shells : ∀x∈Z,word J x.addr 0=some (.ptr x.base)) :
    Merger.Physical.SharedHandle.Creation.Ready ⟨cache.retained.regs,K⟩ I dir cache.l cache.r cache.a cache.b cache.entries := by
  apply Merger.Physical.PaperReplace.GapCreate.ready_frame cache.ready
  intro i hi
  by_cases own : i∈cache.rows
  · obtain ⟨v,hit⟩ := Finmap.mem_iff.mp (cache.rows_live own)
    exact (fixed _ own).trans ((cache.after_ _ _ hit).trans hit.symm)
  have base : i∈(cache.a++cache.b).map Cell.base := by
    simp only [JoinFork.Cache.rows,Merger.Physical.SharedHandle.Alignment.addresses,
      footprint,List.mem_cons,List.not_mem_nil,List.mem_append] at hi own
    tauto
  obtain ⟨v,mem,rfl⟩ := List.mem_map.mp base
  obtain ⟨row,hit,scalar,_⟩ :=
    (Merger.Physical.SharedHandle.Retained.payload_old cache.ready mem).2
  have safe := cache.after_ _ _ hit
  have off : v.base∉Z.map Cell.addr := by
    intro h
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp h
    have ptr := shells x hx
    rw [eq,word,FingerTree.Code.read,safe,Option.map_some,scalar] at ptr
    cases ptr
  exact (edit.2.1 _ off).trans (safe.trans hit.symm)

theorem Wired.shells (q : Wired H K d S T A B l r child leaf root) :
    ∀x∈q.fork.lower++q.fork.upper,word q.intermediate x.addr 0=some (.ptr x.base) := by
  intro x hx
  exact (List.mem_append.mp hx).elim (fun h => (Merger.Physical.SourceSplice.Chain.hasPayload q.fork.lowerHull.chain h).1)
    (fun h => (Merger.Physical.SourceSplice.Chain.hasPayload q.fork.upperHull.chain h).1)

theorem Wired.lower_ready (q : Wired H K d S T A B l r child leaf root) :
    let c := q.fork.lowerCache
    Merger.Physical.SharedHandle.Creation.Ready ⟨c.retained.regs,K⟩ (JoinDelete.inputsAt false S T) q.fork.childDir
      c.l c.r c.a c.b c.entries :=
  retained_ready q.fork.lowerCache q.edit (fun _ hi => q.unchanged (List.mem_append_left _ hi)) q.shells

theorem Wired.upper_ready (q : Wired H K d S T A B l r child leaf root) :
    let c := q.fork.upperCache
    Merger.Physical.SharedHandle.Creation.Ready ⟨c.retained.regs,K⟩ (JoinDelete.inputsAt false (S∪T) ∅) q.fork.topDir
      c.l c.r c.a c.b c.entries :=
  retained_ready q.fork.upperCache q.edit (fun _ hi => q.unchanged (List.mem_append_right _ hi)) q.shells

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
