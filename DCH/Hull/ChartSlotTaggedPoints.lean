module

public import DCH.Hull.ChartSlotTaggedInsert
public import DCH.Hull.ChartGroupWriterSafe
import Mathlib.Tactic

/-! Every publication is ordered and its input and output points remain live after insertion. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

open Buckets (Config)
variable {c c' : Config} {p : Point} {v : Tagged hs hp j}

theorem Paired.retag (ok : Paired c H w mate d p)
    (active : c'.line (c'.tag p)) (fee : exponent c' p=exponent c p)
    (ptr : incidence c' p=incidence c p) : Paired c' H w mate d p := by
  obtain ⟨loc,u,i,rd,link,⟨_,row,hit,x,y,z,idx⟩,free⟩ := ok
  exact ⟨loc,u,i,rd,link,⟨active,row,hit,x,y,z.trans fee.symm,idx.trans ptr.symm⟩,free⟩

theorem added_safe (v : Tagged hs hp j) (p : Point) (big room fresh_)
    {s : Blocks.Work} (state : Blocks.State v db ids s m) :
    let b := (v.add p big room fresh_).ret
    let es := (v.data.frame.add p big room fresh_).data.primary.births
    ∀change∈Group.Native.added p es,Group.Writer.Safe b.data.live change := by
  let f := v.data.frame.epoch.head
  let P := BlockState.primary hs
  let S := (v.add p big room fresh_).ret.data.live
  have eq : S=Insert.insert p v.data.live := (v.data.frame.add p big room fresh_).geometry
  obtain ⟨stage,_⟩ := tagged_stages v p big room fresh_ state
  have one : ((P.singleton p).ret.lines)⊆S := by
    rw [show ((P.singleton p).ret.lines)={p} from P.leaf_set p,eq];simp
  have all_ (r) (ret : r∈(plan (degree j) f.ranks).retired) : (f.blocks.get r).lines⊆S := by
    have hit : r∈f.ranks.flatten := by
      rw [plan_partition (degree j) f.ranks]
      exact List.mem_append_left _ (List.mem_append_left _ ret)
    obtain ⟨b,hb,hr⟩ := List.mem_flatten.mp hit
    rw [eq]
    intro q hq
    refine Finset.mem_insert_of_mem ((mem_blockUnion ..).mpr ⟨f.blocks.get r,?_,hq⟩)
    exact List.mem_flatten.mpr ⟨_,List.mem_map_of_mem hb,List.mem_map_of_mem hr⟩
  dsimp only
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hit
  · change Group.Writer.Safe S ([],[p])
    exact ⟨by simp [Group.Writer.Increasing],by simp,by simp [eq]⟩
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hit
  exact Group.Writer.stages_safe stage one all_ _ he

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
