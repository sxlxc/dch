module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinPortFrame
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceInput
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace PinCourse
open GraphRows SpineCore.Init
variable {x : Data} {root : ℕ} {tab : IncidentTable} {h : Heap} {w : SpineBack.Window}

def resetPin (x : Data) (i : ℕ) (row : TieBookWrapper.Row) :=
  if i ∈ x.all.map Loc.cache then Function.update row 8 Word.nil else row

/-- A graph can be interpreted before the new pins are selected. This comparison
heap is used only for the proof of the logical facts needed to choose a window. -/
theorem resetPins (raw : Raw x root tab h) :
    ∃ g, PinsOnly x h g ∧ Pin.Caches x g := by
  let g := GraphRows.mapped h h.keys.toList (resetPin x)
  have keys : g.keys = h.keys := (GraphRows.mapped_keys ..).trans (by simp)
  have read (i : ℕ) (r) (lk : h.lookup i = some r) : g.lookup i = some (resetPin x i r) := by
    exact GraphRows.mapped_read _ (Finset.mem_toList.mpr (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk))) lk
  refine ⟨g,⟨keys,?_,?_⟩,?_⟩
  · intro i r lk
    have mem : i ∈ h := Finmap.mem_keys.mp (keys ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk))
    obtain ⟨s,rd⟩ := Finmap.mem_iff.mp mem
    obtain rfl := Option.some.inj (lk.symm.trans (read _ _ rd))
    refine ⟨s,rd,fun j ne => ?_⟩
    unfold resetPin
    split
    · rw [Function.update_of_ne ne]
    rfl
  · intro i off
    cases rd : h.lookup i with
    | none =>
      apply Finmap.lookup_eq_none.mpr
      rw [←Finmap.mem_keys,keys,Finmap.mem_keys]
      exact Finmap.lookup_eq_none.mp rd
    | some s => simpa [resetPin,off] using read _ _ rd
  intro v m
  obtain ⟨r,lk,_⟩ := raw.cache _ m
  exact ⟨_,read _ _ lk,.inl (by simp [resetPin,List.mem_map_of_mem (f:=Loc.cache) m])⟩

theorem Circuit.restored (c : Circuit x h w) (sub : w.sites.full ⊆ x.both) (raw : Raw x root tab h) :
    Restored x (GraphRows.placed x root tab h) h := by
  obtain ⟨g,p,free⟩ := resetPins raw
  have circuit := c.move_on sub raw.unique_body p
  have ports : Ports x g w :=
    ⟨circuit.plain,circuit.west,circuit.fresh,circuit.owner,circuit.cut,free⟩
  have current := p.raw raw
  have mask := current.unmask (fun _ _ lk _ m => ports.local current lk m)
  rw [p.placed_eq] at mask
  exact p.restored mask

end PinCourse

end DCH.Unified.Merger.PhysMergerFinal.Finish
