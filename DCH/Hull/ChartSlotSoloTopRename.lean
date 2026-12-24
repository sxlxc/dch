module

public import DCH.Hull.ChartSlotSoloTopBoth
import Mathlib.Tactic

/-! Both returned packets survive address translation. Only the newly allocated records can change names, and every downward edge still points at the very same lower occurrence. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
open PointerMachine HeapFrame JoinDelete
open Merger.Physical (Cell)
open Merger.Physical.SharedHandle.Alignment (Item locate locate_mem addresses)
open Merger.Physical.SharedHandle.Creation (headers cells)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read)
open scoped Classical

variable {H K J : Rows 9} {i j n : ℕ} {x y : Cell} {e : Item} {p : Point}
variable {q : Model}

namespace Upper
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (Links nextAt)
variable {s t u : Machine} {node : ℕ} {d : JoinDelete.Physical.Directory} {v w stop tail : Word}
  {X Y Z : List Cell} {ps : List Point}
open Merger.Physical (head)
open Merger.Physical.SourceSplice (HasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
variable {dir l r : ℕ} {pre post xs : List Cell}

variable {g : Names} {zs : List Promotion}

def moved (g : Names) (z : Promotion) : Promotion :=
  ⟨Lift.moved g z.child,g z.shell,g z.slot,g z.loc⟩

theorem Prepared.rename (ok : Prepared H J node dir zs) (closed : Lift.Closed H)
    (live : node∈H.keys) (root : dir∈H.keys)
    (emb : Embeds g ∅ J K) (held : ∀i∈H.keys,g i=i) :
    Prepared H K node dir (zs.map (moved g)) := by
  have source : aside (zs.map (moved g))=(aside zs).map (Lift.moved g) := by
    simp only [aside,List.map_map];rfl
  have top : above (zs.map (moved g))=(above zs).map (Lift.moved g) := by
    simp only [above,List.map_map];rfl
  have off (i) (hi : i∉H.keys) : g i∉H.keys := by
    intro h
    have eq : g i=i := g.injective (held _ h)
    exact hi (eq ▸ h)
  refine ⟨Lift.retained emb ok.more closed held,
    by rw [source];exact Lift.renamed_chain emb ok.left,
    by rw [top];exact Lift.renamed_chain emb ok.upper,?_,?_,?_⟩
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    obtain ⟨⟨own,name,seen,left,right,parent⟩,tag,loc,up,down⟩ := ok.issued _ ha
    have back := Lift.renamed_read emb parent
    have level := Lift.renamed_read emb up
    rw [word,held _ root] at back
    rw [word,held _ live] at level
    exact ⟨⟨Lift.renamed_read emb own,Lift.renamed_read emb name,Lift.renamed_read emb seen,
      Lift.renamed_read emb left,Lift.renamed_read emb right,back⟩,
      Lift.renamed_read emb tag,Lift.renamed_read emb loc,level,Lift.renamed_read emb down⟩
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    obtain ⟨slot,shell,loc⟩ := ok.fresh _ ha
    exact ⟨off _ slot,off _ shell,off _ loc⟩
  · have dis {A B : List ℕ} (h : A.Disjoint B) : (A.map g).Disjoint (B.map g) := by
      intro i hi hit
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
      obtain ⟨b,hb,eq⟩ := List.mem_map.mp hit
      exact h ha (g.injective eq ▸ hb)
    have first := dis ok.apart.1
    have last := dis ok.apart.2
    rw [List.map_append] at first
    simp only [List.map_map] at first last ⊢
    exact ⟨first,last⟩

theorem Span.fixed (src : Span H xs.reverse stop) (order : zs.map Promotion.child=xs)
    (held : ∀i∈H.keys,g i=i) : (zs.map (moved g)).map Promotion.child=xs := by
  rw [List.map_map,←order]
  apply List.map_congr_left
  intro z hz
  have mem : z.child∈xs.reverse := List.mem_reverse.mpr (order ▸ List.mem_map_of_mem hz)
  obtain ⟨addr,r,rd,_⟩ := src.data _ mem
  change Lift.moved g z.child=z.child
  simp [Lift.moved,held _ (read_live addr),held _ (Finmap.mem_of_lookup_eq_some rd)]

end Upper

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
