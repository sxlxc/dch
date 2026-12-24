module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.WindowInput
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Direct
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap)
open scoped Classical

variable {x : Data} {b : Bool} {f g : Heap}

theorem Live.mono (live : Live x f b) (sub : Seed.Contains f g) : Live x g b := by
  obtain ⟨h,lane,loc⟩ := live.base
  refine ⟨⟨h,lane,?_⟩,fun v m => sub _ _ (live.cache v m),?_,fun c m => ⟨sub _ _ (live.definitions c m).1,sub _ _ (live.definitions c m).2⟩,live.owner⟩
  · intro v m r lk
    obtain ⟨w,rd⟩ := loc v m r lk
    exact ⟨w,sub _ _ rd⟩
  intro c mc
  obtain ⟨a,d,lk⟩ := live.cut c mc
  exact ⟨a,d,sub _ _ lk⟩

theorem Live.faces (live : Live x f b) {v n p} (adj : ShadowNeighbors (x.lane b) v n p) :
    Shadow.Facing f false v n ∧ Shadow.Facing f true v p := by
  obtain ⟨h,lane,loc⟩ := live.base
  obtain ⟨i,hi,rfl,rfl,rfl⟩ := adj
  obtain ⟨_,_,_,_,_,_,rd⟩ := lane.cells i hi
  have mv := List.getElem_mem hi
  obtain ⟨_,lk⟩ := loc _ mv _ rd
  have more (w : Loc) (hw : w ∈ x.lane b) :
      Shadow.Cache f w ∧ ∃ row, f.lookup w.addr = some row ∧ row 2 = .ptr w.cache := by
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hw
    obtain ⟨_,_,_,_,_,_,read⟩ := lane.cells j hj
    obtain ⟨_,found⟩ := loc _ (List.getElem_mem hj) _ read
    exact ⟨live.cache _ (List.getElem_mem hj),_,found,rfl⟩
  refine ⟨⟨live.cache _ mv,⟨_,lk,?_⟩,?_⟩,⟨live.cache _ mv,⟨_,lk,?_⟩,?_⟩⟩
  · change next _ _ = _
    simp [next]
  · exact fun w hw => more w (List.mem_of_getElem? hw)
  · change prev _ _ = _
    rw [prev,← List.map_take,List.getLast?_map]
  exact fun w hw => more w (List.mem_of_mem_take (List.mem_of_getLast? hw))

end DCH.Unified.Merger.DisjointCoreTwoPhase.Direct
