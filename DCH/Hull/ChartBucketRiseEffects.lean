module

public import DCH.Hull.ChartBucketRiseLink
import Mathlib.Tactic

/-! Exact resource and disjointness consequences of installing both
new pages. The old registry, user frame and active images are unchanged. -/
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

namespace Linked
variable {names : Names}
    (ln : Linked c post m b src dst epoch z l k' p hd hd' f fb A names)
include ln


theorem detached : Detached post dst.heap b epoch := ln.top.new_.detached

theorem continuation (q : Rows 6) : Continuation c post q q fb :=
  (ln.add.continuation _ fb).trans (ln.top.new_.continuation _ _)

theorem potential : post.potential b epoch=c.potential m epoch :=
  ln.top.new_.potential.trans ln.add.potential

theorem space : post.space dst.heap b≤c.space src.heap m+72 := by
  have step := ln.add.space
  have parent_ := ln.top.space
  omega

theorem retained : Retained c src.heap dst.heap := by
  apply ln.add.retained.trans (ln.add.continuation ∅ fb)
  intro i hi
  have mem := line_live (c:=pause names.installed) ln.top.before hi
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp mem
  exact (ln.top.save _ _ rd).trans rd.symm

theorem active (i) :
    post.active i ↔ i=epoch.tree.fresh ∨ i=epoch.tree.fresh+2 ∨ c.active i := by
  rw [ln.top.new_.growth.active,ln.add.growth.active]

theorem address : post.page=Function.update (Function.update c.page (epoch.tree.fresh+2) p)
    epoch.tree.fresh names.page := by
  rw [ln.top.new_.name,ln.add.name]

theorem old (i) (hi : c.active i) :
    post.active i ∧ post.page i=c.page i ∧ b (post.page i)=m (c.page i) ∧
      post.registry.nodes.address (.head i)=c.registry.nodes.address (.head i) := by
  have hit := (ln.add.growth.active _).mpr (Or.inr hi)
  refine ⟨(ln.active i).mpr (Or.inr (Or.inr hi)),(ln.top.new_.growth.address _ hit).trans
    (ln.add.growth.address _ hi),?_,?_⟩
  · have one : c.page i≠p := fun eq => ln.add.slot.new (eq ▸ ln.add.before.joint.allocated _ hi)
    have two : names.installed.page i≠names.page :=
      fun eq => ln.top.new_.slot.new (eq ▸ ln.add.detached.joint.allocated _ hit)
    rw [ln.top.new_.growth.address _ hit,ln.top.new_.fleet,Enrol.extend,Function.update_of_ne two,
      ln.add.growth.address _ hi,ln.add.fleet,Enrol.extend,Function.update_of_ne one]
  · exact (ln.top.new_.growth.back _ hit).trans (ln.add.growth.back _ hi)

theorem main : post.page epoch.tree.fresh=names.page ∧ b names.page=Enrol.start names.header := by
  rw [ln.address,Function.update_self,ln.top.new_.fleet,Enrol.extend,Function.update_self]
  exact ⟨rfl,rfl⟩

theorem sibling : post.page (epoch.tree.fresh+2)=p ∧ b p=Enrol.start hd' := by
  have ne : p≠names.page := fun eq => ln.top.new_.slot.new
    (eq ▸ (show p∈names.installed.pages by rw [ln.add.pages];simp))
  rw [ln.address,Function.update_of_ne (show epoch.tree.fresh+2≠epoch.tree.fresh by omega),
    Function.update_self,ln.top.new_.fleet,Enrol.extend,Function.update_of_ne ne,ln.add.fleet,
    Enrol.extend,Function.update_self]
  exact ⟨rfl,rfl⟩

theorem rightBack : ∃row,dst.heap.lookup p=some row ∧
    row 4=.ptr (post.registry.nodes.address (.head (epoch.tree.fresh+2))) := by
  have live := (ln.add.growth.active _).mpr (Or.inl rfl)
  obtain ⟨row,rd,back⟩ := ln.add.back
  rw [ln.top.new_.growth.back _ live]
  exact ⟨_,ln.top.save _ _ rd,back⟩

theorem topBack : ∃row,dst.heap.lookup names.page=some row ∧
    row 4=.ptr (post.registry.nodes.address (.head epoch.tree.fresh)) := ln.top.new_.back

theorem images : Flat.images post b=Flat.images c m := ln.top.new_.images_eq.trans ln.add.images_eq

theorem saved (earlier : Preserves q src.heap) (off : p∉q.keys) : Preserves q dst.heap :=
  fun _ _ rd => ln.top.save _ _ (ln.add.saved earlier off _ _ rd)

theorem keep (prev : Preserves source (frozen c m src.heap)) (off : p∉source.keys) (free : hd'∉source.keys) :
    Preserves source (frozen post b dst.heap) := ln.top.keep (ln.add.keep prev off free)

theorem catalog (old : Catalog c source epoch fb) : Catalog post source epoch fb :=
  ln.top.new_.catalog (ln.add.catalog old)

theorem public_ (old : Public c src.heap)
    (page : ∀row,src.heap.lookup p=some row → ∀x,row 0≠.scalar x) :
    Public post dst.heap := by
  apply ln.top.new_.public_
  · have prev := ln.add.public_ old page
    intro i hi row hit
    obtain ⟨_,rd,_⟩ := (ln.add.detached.joint.fleet.slots i hi).ports
    obtain rfl := Option.some.inj (hit.symm.trans (ln.top.built.keep _ _ rd))
    exact prev i hi _ rd
  · obtain ⟨_,_,_,_,⟨_,rd,ptr⟩,_⟩ := ln.top.visible
    intro row hit t
    obtain rfl := Option.some.inj (rd.symm.trans (LeafPage.data hit))
    have code : row 0=.ptr _ := ptr
    simp [code]

end Linked
end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
