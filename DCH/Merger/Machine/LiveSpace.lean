module

public import DCH.Merger.Machine.IndexTable
import Mathlib.Tactic

/-! Every permanent heap record is a directory, a source header, a
caller base, a source shell or a union handle. Counting this cover
proves the live space bound for every represented public state. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Creation
open PointerMachine FingerTree.Code SourceSplice Alignment
open scoped Classical

theorem Ready.primary_in {m I dir l r A B es} (s : Ready m I dir l r A B es) {e : Item} (he : e∈es) :
    e.group.primary∈A++B := by
  have eq := e.group.select
  cases hl : e.group.owners.left with
  | none =>
    apply List.mem_append_right
    change e.group.primary∈cells true A B
    rw [←show es.filterMap (fun f => f.group.owners.atSide true)=cells true A B from s.side true]
    exact List.mem_filterMap.mpr ⟨e,he,by simpa [Owners.atSide,hl] using eq⟩
  | some q =>
    obtain rfl : q=e.group.primary := by simpa [hl] using eq
    apply List.mem_append_left
    change e.group.primary∈cells false A B
    rw [←show es.filterMap (fun f => f.group.owners.atSide false)=cells false A B from s.side false]
    exact List.mem_filterMap.mpr ⟨e,he,hl⟩

theorem Ready.size {m I dir l r A B es} (s : Ready m I dir l r A B es) (covered : Covered m.heap dir l r A B es) :
    m.heap.keys.card≤3*(1+I.left.length+I.right.length) := by
  let pts := es.map (fun e => e.group.primary.point)
  have points : pts.toFinset⊆((A++B).map Cell.point).toFinset := by
    intro v hv
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (s.primary_in he))
  have sizes := (Finset.card_le_card points).trans (List.toFinset_card_le _)
  rw [List.toFinset_card_of_nodup s.points] at sizes
  have cap := (Finset.card_le_card covered).trans (List.toFinset_card_le _)
  have left := congrArg List.length s.left
  have right := congrArg List.length s.right
  simp only [footprint,List.length_cons,List.length_append,List.length_map] at sizes left right cap
  omega

theorem Rep.live {s I loc bases} (h : Rep s I loc bases) :
    s.heap.keys.card≤3*(1+I.left.length+I.right.length) := by
  obtain ⟨dir,l,r,A,B,es,ready,cover,_,_⟩ := h
  exact ready.size cover

end DCH.Merger.Physical.SharedHandle.Creation
