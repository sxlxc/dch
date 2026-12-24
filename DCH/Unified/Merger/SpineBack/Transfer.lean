module
public import DCH.Unified.Merger.SpineBack.Fees
public import DCH.Unified.Merger.SpineBack.Carry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical

open DisjointCoreBack Extract ArchivePath

variable {x : Data} {base g h f k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {I A : Inputs} {G : Finset Point} {u : Name} {d : Bool}
variable {w : Window}

variable {old : Data} {prior detached threadedHeap : Heap} {z : Hull.Window}
  {v : TieBookWrapper.Data} {xs : List Point} {J : Inputs} {K : Finset Point}

/-- Facts at the end of archive publication, before sewing the public hull. -/
structure Transfer (side : Bool) (old x : Data) (tab : IncidentTable) (w : Window) (I J : Inputs)
    (K G : Finset Point) (prior detached threadedHeap source h : Heap) : Prop where
  order : spine x = w.sites.full
  lanes : ∀ d, x.lane d = (w.cuts d).full
  paths : ∀ d, Track x d (w.clipped d) (w.stop d)
  owners : OwnerFrame x tab h w.band.mid
  ends : ∀ d, CutFrame x d (w.cuts d).mid h
  caches : Pin.Caches x h
  support : Supported x J G h
  outer : Ports detached source (w.left ++ w.right)
  inner : Ports threadedHeap source w.fresh
  contacts : ∀ᶠ t in levels, ∀ c, Geometry t (painted t I K) old prior c →
    Coverage side old x w t (painted t I K) (painted t J G) c prior h

theorem Transfer.ready {side : Bool} {s : State} {placed source : Heap}
    (a : Transfer side old x tab w I J K G prior detached threadedHeap source h)
    (ports : Ports source h w.ids)
    (hand : Handoff w s r detached threadedHeap)
    (geo : ∀ᶠ t in levels, ∃ c, Geometry t (painted t I K) old prior c)
    (sk : Skeleton x z v xs base) (mask : Mask placed h (schedule x))
    (live : LiveGraph x r g (z.heap v xs placed) tab) :
    Ready x tab w J G r (z.heap v xs placed) (z.heap v xs h) := by
  have eq : addresses x = w.left ++ (w.fresh ++ w.right) := by
    simp only [addresses,a.order,Slice.full,List.map_append,Window.left,Window.fresh,Window.right]
  have move {ls : List ℕ} (chain : line h ls) (sub : ls ⊆ addresses x) :
      line (z.heap v xs h) ls :=
    Ports.move (fun _ n _ lk => ⟨_,(hullKeep sk (areaSite (sub n))).trans lk,rfl,rfl⟩) chain
  have pm := hullMask (z:=z) (v:=v) (xs:=xs) mask
  have root : r ∉ area x := by
    intro n
    apply (List.nodup_cons.mp live.graph.unique).1
    have mem := inside n
    simp only [internals,List.mem_append] at mem
    simp only [List.mem_append]
    tauto
  refine ⟨⟨a.order,a.lanes,a.paths,?_,?_,?_,?_,?_⟩,pm,
    (unmasked pm root).trans (Placement.header live.graph (fun _ m => List.mem_toFinset.mp m) live.placed),
    move ((a.outer.through ports ?_).move hand.exterior) ?_,
    move ((a.inner.through ports ?_).move hand.newSpine) ?_⟩
  · intro o mo high off
    rw [hullKeep sk (areaOwner mo)]
    exact a.owners o mo high off
  · intro b cut mc l r br row lk
    rw [hullKeep sk (areaCut mc)] at lk
    exact a.ends b cut mc l r br row lk
  · intro v mv
    rw [hullKeep sk (areaCache mv)]
    exact a.caches _ mv
  · filter_upwards [a.support] with t before
    exact before.move fun _ mv => hullKeep sk (areaCache mv)
  · filter_upwards [geo,a.contacts] with t geom cover
    obtain ⟨col,proof⟩ := geom
    intro b P v mv eligible pos zone y my range
    unfold Extract.Pin
    rw [hullKeep sk (areaCache (inAll mv))]
    exact recoverPins proof (cover col proof) b P v mv eligible pos zone y my range
  all_goals
    intro i n
    simp only [eq,Window.ids,List.mem_append] at n ⊢
    tauto

end DCH.Unified.Merger.SpineBack
