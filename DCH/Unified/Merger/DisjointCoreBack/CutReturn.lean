module
public import DCH.Unified.Merger.DisjointCoreBack.CutHook
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open DisjointCoreCreate Mark
namespace Slab


theorem Hook.keys (e : Hook) (j : Fin 10) (cs : List Cut) (h : Heap) :
    (e.forward j cs h).keys = h.keys := by
  unfold forward
  cases e.pre <;> simp

/-- The empty replacement sends the old predecessor straight to the successor.
Otherwise stamp the new head and pass the new tail to the successor. -/
def prepareBack : Micro := .ifEq 1 8 (.copy 3 1) (.write 5 7 3)

def hook (j : Fin 10) := Routine.seq 8 (forward j)
  (.seq 8 (prepareBack.toRoutine 8) (poke 2 7 1))

def Hook.result (e : Hook) (j : Fin 10) (cs : List Cut) (h : Heap) :=
  let g := updField (e.forward j cs h) (cs.map Cut.addr).head? 7 (optPtr e.pre)
  updField g e.post 7 (optPtr (tail cs e.pre))

theorem hook_runs {cs : List Cut} {e : Hook} (j : Fin 10) {h : Heap} (rows : track h cs)
    (root : e.root ∈ h.keys) (pre : Live h e.pre) (post : Live h e.post) :
    ∃ t, (hook j).Runs ((⟨e.regs,h⟩ : Mem).put 0 (frontCut cs)) t (5*cs.length+16) h.keys.card ∧
      t.heap = e.result j cs h := by
  obtain ⟨s,run,hp,last,right,left,nil,head⟩ := forward_runs j rows root pre
  have dom : s.heap.keys = h.keys := hp ▸ e.keys j cs h
  let g := updField s.heap (cs.map Cut.addr).head? 7 (optPtr e.pre)
  have mid : ∃ u, prepareBack.exec s = some u ∧ u.heap = g ∧
      u.reg 1 = optPtr (tail cs e.pre) ∧ u.reg 8 = .nil ∧ u.reg 2 = optPtr e.post := by
    cases cs with
    | nil =>
      refine ⟨s.put 1 (optPtr e.pre),?_,rfl,rfl,nil,right⟩
      simp [prepareBack,Step.exec,last,nil,tail,optPtr,left]
    | cons c cs =>
      obtain ⟨⟨_,lk,_⟩,_⟩ := rows
      have mem := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
      obtain ⟨r,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (dom.symm ▸ mem))
      obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp
        (show ((c::cs).map Cut.addr).getLast?.isSome by simp)
      rw [List.map_cons] at hi
      refine ⟨⟨s.reg,g⟩,?_,rfl,?_,nil,right⟩
      · simp [prepareBack,Step.exec,last,nil,tail,hi,head,frontCut,front,optPtr,left,g,updField,rd]
      simp [last,tail,hi]
  obtain ⟨u,ev,eq,prev,zero,addr⟩ := mid
  have step : (prepareBack.toRoutine 8).Runs s u 2 s.size := (Step.sound _ _ ev).1
  have keys : u.heap.keys = h.keys := by rw [eq,updField_keys,dom]
  have finish := poke_runs 7 addr zero prev (fun i m => keys.symm ▸ post i m)
  refine ⟨_,(Routine.seq_runs 8 run (Routine.seq_runs 8 step finish)).mono (by omega)
    (by simp [Store.size,keys,dom]),?_⟩
  change updField u.heap _ _ _ = _
  rw [eq,Hook.result]
  simp only [g,hp]

end Slab

end DCH.Unified.Merger.DisjointCoreBack
