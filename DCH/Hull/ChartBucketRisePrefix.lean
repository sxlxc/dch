module

public import DCH.Hull.ChartBucketRiseExecute
public import DCH.Hull.ChartBucketFitCheck
import Mathlib.Tactic

/-! The entry plan certifies the physical split preconditions after any
prefix of endpoint writes. The old payload publication is re-used
until the retire and install pass. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves SideAt)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open PairPage (Seat Named Child)
open scoped Classical

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u v : Split.Log.Mem} {l : Side}
    {h k q source : Rows 6} {m b : Fleet}

variable {slot : ResidentFleet.Slot} {j side left_ right_ root : ℕ} {ord nav : List ℕ} {db : DB}
open BucketMemory.Native (Joint)
open NavigationSpliceRepack (localKept)
open PairPage (Bare plain mask mask_project kept_page mask_keep mask_keys hidden opaque_)
open QueryPageMachine (selected directory)
open HierarchySeekMachine (Held Handles)
variable {f : Named→ℕ} {cs : List Cell} {es : List Entry} {keys : ℕ→ℕ}
open NavigationChildren (cells)
variable {s t : PairPage.Mem} {i next d n : ℕ} {y : Child} {q' : Rows 6} {e : Entry}
variable {w : Word}

open Batch (atExtra Extras)
open PairPage (mask_lookup)
variable {e' : Extras} {out : Epoch}


variable {A : Finset ℕ} {frame own after : Rows 6}

namespace Rise
open NavigationPublishSplit (footprint)
open Shield (More marker)
open NavigationCommit (higher)
open Merger.Physical.BridgeCode (Script Atom ops)
variable {k' : Side} {ord' nav' : List ℕ} {p hd hd' : ℕ}

open Enrol (Book Added Vacant expand)
variable {P : Config} {w' : Fin 6→Word} {book : Book} {s' t' : PairPage.Mem}

variable {P' : Config} {m' b' : Fleet} {src dst after_ : Split.Log.Mem}
    {id_ : Branch→ℕ} {node other : Branch} {pick : Branch→ℕ}

open Split.Log (high)
variable {ev : Sentinels.Symbolic.Event} {N M : ℕ}

open Arena (clearedRows)
open Split.Log (estimate Raw)
variable {view : Rows 6}

variable {u' v' : Device} {e₀ : Fin width_→Word}

open Perturb Filter IntervalTree.BTree
variable {ticket : Point→ℕ} {ids : List ℕ} {rs : List Sentinels.Symbolic.Report} {η : ℝ}

local notation "ρ" => NavigationRoute.port
variable {before_ found : Full}

open Maintenance
open Sentinels.Symbolic (powers)
variable {xs : List Leaf} {rep : Sentinels.Symbolic.Report}


def interim (c : Config) (epoch : Epoch) (xs : List Leaf) :=
  (Sentinels.Symbolic.keys baseHeap.toVerticalHeap c.point (powers c.tag) (degree c.exponent)
    epoch xs).ret.data

def values (c : Config) (η : ℝ) (xs : List Leaf) := xs.map (fun x => x.value c.tag η)
def stageOf (p : Stream.Plan c epoch η ids ticket rs) (xs : List Leaf) :=
  (Maintenance.keys p.hp (degree c.exponent) p.old.state.decoder p.old.state.shadow (values c η xs)).ret

theorem range (c : Config) (x : Leaf) (η : ℝ) : x.value c.tag η∈Set.Icc (-1) 1 := by
  unfold Leaf.value
  cases x.atom with
  | bottom => exact Sentinels.encode_bounded ⊥
  | top => exact Sentinels.encode_bounded ⊤
  | finite p => exact Sentinels.encode_bounded (p.number c.tag η)

theorem projected (c : Config) (epoch : Epoch) (ids : List ℕ) (ticket : Point→ℕ) (rs : List Sentinels.Symbolic.Report)
    (xs : List Leaf) :
    ∀ᶠ η in PositiveLimit,∀p : Stream.Plan c epoch η ids ticket rs,
      (interim c epoch xs).real c.tag η=Relabel.mutable p.old.state.order (stageOf p xs) := by
  filter_upwards [(Sentinels.Symbolic.keys_real baseHeap.toVerticalHeap c.point c.tag (degree c.exponent)
    epoch xs).2] with η equal
  intro p
  have eq : (Maintenance.keys baseHeap.toVerticalHeap (degree c.exponent) c.point (epoch.real c.tag η)
      (values c η xs)).ret=(interim c epoch xs).real c.tag η :=
    congrArg Cslib.Algorithms.Lean.TimeM.ret equal
  rw [p.old.state.state,p.old.state.point,(Relabel.keys_projects _ _ _ _ _ _).1] at eq
  exact eq.symm

theorem catalog (p : Stream.Plan c epoch η ids ticket rs) (large : 256≤c.exponent)
    (eq : (interim c epoch xs).real c.tag η=Relabel.mutable p.old.state.order (stageOf p xs)) :
    ∃v : Packet.Catalog c (interim c epoch xs) η,
      v.state.blocks=p.old.state.blocks ∧ v.state.shadow=stageOf p xs := by
  let v := p.old.state
  have hg := (epoch_parameters large).1
  obtain ⟨sound,scope,added,_⟩ := keys_sound hg p.hp v.decoder v.shadow v.sound v.pool v.scope (values c η xs)
  have pub := keys_published hg p.hp v.decoder v.tag v.shadow v.sound v.pool v.scope
    (p.frame++p.gone) p.published (values c η xs)
  have domain (x) (hx : x∈(stageOf p xs).endpoints.root.forget.keys) : x∈Set.Icc (-1) 1 := by
    rcases (added x).mp hx with new_ | old
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp new_
      exact range c a η
    · exact v.domain x old
  have sub : SubPublished (stageOf p xs) v.activity v.tag (catalogs (catalogsOf v.blocks v.parts)) := by
    intro i row rd
    exact v.published i row ((p.published i row).mpr ((pub i row).mp rd))
  let after_ : Batch.Window c (interim c epoch xs) [] η :=
    ⟨v.order,stageOf p xs,v.decoder,v.tag,eq,v.point,v.activity,sound,domain,v.blocks,v.parts,v.few,v.ticket,
      sub,v.pool,scope,v.injective,by simp,by simp,by simp⟩
  exact ⟨⟨after_,p.old.registry⟩,rfl,rfl⟩

theorem prefix_current (logical : Stream.Legal c epoch ids ticket rs) (large : 256≤c.exponent)
    (xs : List Leaf) : Packet.Current c (interim c epoch xs) := by
  filter_upwards [logical,projected c epoch ids ticket rs xs] with η ok project
  exact ⟨(catalog ok.choose large (project _)).choose⟩

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
