module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowPromote
import Mathlib.Tactic

/-! The final physical publication in an insertion names exactly the surviving root's catalog. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
open PointerMachine HeapFrame Parametric Outer Catalog Kinetic Epoch.Group Group.Native IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
open IntervalTree.BucketMemory.Native.Historical (Preserves)
open scoped Classical
namespace Marker
variable {g : Point → ℕ} {ps xs ys : List Point} {p q : Point} {c : Config}
  {w frame book next after : Rows 6} {s t : Desk} {piece : Piece} {pieces_ : List Piece}
  {head_ tag : Word} {fb : Fallback} {x : Fin 6 → Word}

open Writer.Window (PatchAt CursorAt)
open Buckets.PairPage (mask)
open JoinDelete (newlyVisible)
open Buckets.Packet (LineStack)
open Kinetic.Tournament
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {D : ℕ → ℕ} {V : Type} {hp : VerticalHeap V D} {j : ℕ}
  {v : Tagged hs hp j} {live : p∈v.data.live} {big : 256≤j}
  {before after_ : List Point} {A : Finset ℕ} {origin : Desk}

open Merger.Physical.SourceSplice (nextAt Links)
variable {m : Rows 6} {loc : Point → ℕ} {H : Rows 9} {mate : ℕ → ℕ}
  {d : JoinDelete.Physical.Directory} {S : Finset Point} {root : Word}
  {cell : Merger.Physical.Cell} {cs : List Merger.Physical.Cell} {is : List ℕ}

variable {db : Slot.Table (epochHeight j)} {ids : List ℕ}
  {z k : Rows 6} {u : Desk}

open SingletonEdit Grove Upward
open Merger.Physical.SourceSplice (Thread)
open Solo (PlacedReport original_node changed after_chain return_card LinkedRoot Unmoved)
variable {nextMate : ℕ → ℕ} {node : ℕ} {K : Rows 9} {b : Rows 6}
  {X : List Merger.Physical.Cell}

variable {evidence : Prop} {ρ : Word}

open ChainTree
variable {r : Route (epochHeight j)} {mid : Rows 6}

open Buckets.Stream (Input)
variable {prefix_ : List SCall} {owner : List ℕ} {rows : Rows 6}
  {room : v.data.count+1≤2^(j+1)} {fresh : p∉v.data.live}

theorem finalCall {h dep : ℕ} (c : Cache Catalog.Tree dep) (tag : Point → ℕ)
    (ranks : List (List (Route dep))) (events : List (Outer.Birth rep))
    (base : ℕ) (ps : List Point) (owner : List ℕ) :
    let seed := (Catalog.build base h ps).ret
    let pub := Catalog.publish h c seed.next seed.tree ranks events
    ∃prefix_ last,Sentinels.Symbolic.Call.publish owner (symbolicReports none none seed.born)::
      pub.changes.map (Promotion.symbolic tag) =
        prefix_++[.publish last (buildSymbolic none none (sequence pub.tree)).ret] := by
  induction ranks generalizing events base ps owner with
  | nil =>
    refine ⟨[],owner,?_⟩
    simp only [Catalog.publish,Catalog.build_sequence]
    rfl
  | cons row ranks ih =>
    cases events with
    | nil =>
      refine ⟨[],owner,?_⟩
      simp only [Catalog.publish,Catalog.build_sequence]
      rfl
    | cons x xs =>
      let seed := (Catalog.build base h ps).ret
      let gone := (Catalog.collect (seed.tree::row.map c.get)).ret
      let made := (Catalog.build seed.next h x.chain).ret
      let job : Promotion := ⟨x.rank,gone,made⟩
      obtain ⟨prefix_,last,eq⟩ := ih xs seed.next x.chain (IntervalTree.Maintenance.retiredHandles tag job)
      exact ⟨.publish owner (symbolicReports none none seed.born)::prefix_,last,
        congrArg (List.cons (.publish owner (symbolicReports none none seed.born))) eq⟩

def Carried (v : Tagged hs hp j) (p : Point) (big : 256≤j) (room fresh)
    (i : Route (epochHeight j)) :=
  (plan (degree j) v.data.frame.epoch.head.ranks).retired++v.data.frame.epoch.head.free =
    i::(v.add p big room fresh).ret.data.frame.epoch.head.free

theorem carried (v : Tagged hs hp j) (p : Point) (big room fresh) :
    ∃i,Carried v p big room fresh i := by
  obtain ⟨i,_,pick,_⟩ := Slot.tagged_choice v p big room fresh
  exact ⟨i,pick⟩

theorem promotion (pick : Carried v p big room fresh r) :
    let a := (v.add p big room fresh).ret
    let job := Journal.emitAdd v p big room fresh
    (∃prefix_ last,job.journal.ret =
      prefix_++[.publish last (buildSymbolic none none (sequence (a.data.frame.chunks.get r))).ret]) ∧
    (∀i∈a.data.frame.epoch.head.ranks.flatten,i≠r →
      ∃u∈v.data.frame.epoch.head.ranks.flatten,a.data.frame.chunks.get i=v.data.frame.chunks.get u) := by
  let step := v.data.frame.add p big room fresh
  let a := (v.add p big room fresh).ret
  let f := v.data.frame
  let table := f.store
  let tag := a.book.tag
  let seed := (Catalog.build table.fresh (rankBudget j) [p]).ret
  let pub := Catalog.publish (rankBudget j) table.chunks seed.next seed.tree
    table.head.ranks step.data.primary.births
  obtain ⟨_,_,one,issued,_⟩ := add_origin hs table (degree j) (rankBudget j) p step.data step.returned
  obtain ⟨i,_,chosen,ranks,_⟩ := Slot.tagged_choice v p big room fresh
  obtain rfl := (List.cons.inj (pick.symm.trans chosen)).1
  have eq := add_layout hs table (degree j) (rankBudget j) p step.data step.returned
    f.epoch.valid.1.distinct
  rw [step.updated] at eq
  let plan_ := plan (degree j) f.epoch.head.ranks
  change a.data.frame.epoch.head.ranks.flatten.map a.data.frame.chunks.get=
    pub.tree::(plan_.first++plan_.tail.flatten).map table.chunks.get at eq
  change a.data.frame.epoch.head.ranks=plan_.finish _ at ranks
  rw [ranks,flatten_finish,List.map_cons] at eq
  obtain ⟨key,same⟩ := List.cons.inj eq
  constructor
  · change ∃(l : List SCall) (last : List ℕ),(step.data.emit tag).ret=
      l++[.publish last (buildSymbolic none none (sequence (a.data.frame.chunks.get r))).ret]
    rw [key,(step.data.emit_ok tag).1,Added.symbolic,one,issued]
    exact finalCall (h:=rankBudget j) table.chunks tag table.head.ranks step.data.primary.births
      table.fresh [p] []
  intro i hi other
  change i∈a.data.frame.epoch.head.ranks.flatten at hi
  rw [ranks,flatten_finish] at hi
  have mem := (List.mem_cons.mp hi).resolve_left other
  obtain ⟨u,hu,tree⟩ := List.mem_map.mp (same ▸ List.mem_map_of_mem (f:=a.data.frame.chunks.get) mem)
  refine ⟨u,?_,tree.symm⟩
  rw [plan_partition (degree j)]
  rw [List.append_assoc];exact List.mem_append_right _ hu

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
