module

public import DCH.Hull.ChartBucketRisePatchCrossDivide
import Mathlib.Tactic

/-! Move the disjoint sibling bounds through both registry admissions and removal of the caller's frame. -/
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

namespace ChildEdit
variable {names : Names} {g : ℕ} {a' : Layout}
open Incremental.ResidentBase (emptyImage)


namespace Ancestor
open Carry (Tip Tier Shelf Agree namedStore namedFocus Element)
open NavigationRepairFocus (prior following)
variable {height : ℕ} {parent : Tier (height+2)} {nodeX : Tier (height+1)}
    {page : ℕ→ℕ} {T L R : Layout}

open NavigationRepack (Resident)
open NavigationPublishSplit (Published available)
open NavigationBuildMachine (Bounds)
open PageEditMachine (Kept Ref)
open PagePackMachine (Forest)
open Shield (More marker Visible)
open NavigationSpliceRepack (hide localKept)
open NavigationChildren (start)
open Incremental.ResidentBase (Image emptyImage)
open Merger.Physical.BridgeCode
variable {α : Type} {addr token : α→ℕ} {tag : Point→ℕ}
    {st : Sentinels.Symbolic.RecordKeys.Store α}
    {image : Image} {reg : ℕ} {item₁ item₂ : Item α}
    {A' B : Finset ℕ} {base : Rows 4}


variable {remaining : Finset ℕ}

def ApartBound (c : Config) (h : Rows 6) (fb : Row) (remaining : Finset ℕ)
    (z y : Parent) (a : Layout) :=
  let scope := region h (remaining∪(a.mask (c.page y.1)).toFinset)
  Bounds id (Carry.slot scope) fb c.tag scope (Carry.key c c.page 1 z)

theorem across
    (ln : Linked post P b b' v dst epoch z l k' p a.header hd (flags a r epoch) fb
      (frame.keys∪images post b) names)
    (fresh : ∀i∈v.heap.keys,i∉remaining) {e₁ : Item ℕ}
    (proof_ : Cross v.heap fb post.tag ((frame.keys∪images post b)∪(cells a'.children).toFinset)
      reg a'.descriptor e₁)
    (rep : Resident v.heap reg a'.descriptor a'.header image n a'.ordinary a'.history) :
    let scope := region (mask dst.heap frame.keys) (remaining∪(a'.mask reg).toFinset)
    Bounds id (Carry.slot scope) fb post.tag scope e₁ := by
  have now := proof_ rep
  dsimp only at now
  rw [around] at now
  have via : Kept (Arena.project v.heap) (Arena.project (F:=4) dst.heap) :=
    fun i row rd => NavigationSpliceRepack.projected ln.top.save i row (ln.add.project i row rd)
  apply Carry.to_slot
  apply now.mono
  rw [mask_project,region,mask_project]
  intro i row rd
  rw [mask_lookup] at rd
  split at rd
  · contradiction
  rename_i off_
  have live : i∈v.heap.keys := (Arena.project_keys _) ▸ Finmap.mem_of_lookup_eq_some rd
  have frame_ : i∉frame.keys := fun hi => off_ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ hi)))
  have out : i∉remaining∪(a'.mask reg).toFinset := by
    intro hit
    rcases Finset.mem_union.mp hit with h|h
    · exact fresh i live h
    rcases mask_iff.mp (List.mem_toFinset.mp h) with mem|mem
    · exact off_ (Finset.mem_union_right _ (List.mem_toFinset.mpr mem))
    exact off_ (Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr mem)))
  rw [lookup_mask _ out,lookup_mask _ frame_];exact via _ _ rd

theorem cross_both
    (all_ : Installed c post P epoch fb x z o a r u v dst b b' source q frame l k' j p d hd
      ord nav ord' nav' names)
    (fresh : ∀i∈v.heap.keys,i∉remaining)
    (cross_ : Crossed v.heap fb post.tag
      ((frame.keys∪images post b)∪(cells ((joined r j).drop (degree c.exponent))).toFinset)
      ((frame.keys∪images post b)∪(cells ((joined r j).take (degree c.exponent))).toFinset)
      (c.page z.1) a.descriptor p d (namedSide c l) (namedSide c k')) :
    let L := first a r epoch j (degree c.exponent) ord nav
    let R := second a r epoch j (degree c.exponent) d hd ord' nav'
    ApartBound P (mask dst.heap frame.keys) fb remaining (z.1,l) (epoch.tree.fresh+2,k') R ∧
    ApartBound P (mask dst.heap frame.keys) fb remaining (epoch.tree.fresh+2,k') (z.1,l) L := by
  have st := all_.st
  have ln := all_.ln
  have addr := (ln.old _ ((st.g.active _).mpr (Or.inr st.active))).2.1.trans (st.g.address _ st.active)
  have low := across (a':=second a r epoch j (degree c.exponent) d hd ord' nav') ln fresh
    cross_.1 all_.made.twins.right.resident
  have high := across (a':=first a r epoch j (degree c.exponent) ord nav) ln fresh
    cross_.2 all_.made.twins.left.resident
  rw [namedSide,Carry.datum_eq] at low high
  dsimp only [ApartBound]
  rw [Carry.key_node,Carry.key_node,addr,ln.sibling.1]
  simp only [Carry.datum,ln.tag,st.g.tag] at low high ⊢
  exact ⟨low,high⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
