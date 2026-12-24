module

public import DCH.Hull.ChartBucketRisePatchFitItems
import Mathlib.Tactic

/-! A no-split unwind preserves the other children as a disjoint forest. -/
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

open Sentinels.Symbolic (nodes powers)
variable {α : Type} {g₀ g₁ : ℕ → Sentinels.Symbolic.Site} {tX : Tier n} {yT : Tier (height+1)}
    {ok_ pred_ : Tier n → Prop} {qX : Sentinels.Symbolic.Page (Tier n)}
namespace SymbolicPath

theorem unique (logical : Packet.Current c epoch) : epoch.tree.root.nodes.Nodup := by
  obtain ⟨η,⟨p⟩⟩ := logical.exists
  have keys : epoch.tree.real c.tag η=p.state.shadow.endpoints := congrArg (fun z => z.endpoints) p.state.state
  rw [←Sentinels.Symbolic.Root.nodes_real c.tag η]
  have root_ : epoch.tree.root.real c.tag η=p.state.shadow.endpoints.root := congrArg (fun z => z.root) keys
  rw [root_]
  exact p.state.sound.tree.2.1

def cluster (n : ℕ) (es : List (Sentinels.Symbolic.Item (Tier n))) :=
  es.flatMap (fun e => nodes n e.data)

theorem cluster_middle (ls rs : List (Sentinels.Symbolic.Item (Tier n))) (t : Tier n) :
    (cluster n (ls++Sentinels.Symbolic.entry n t::rs)).Perm
      (nodes n t ++ cluster n (ls++rs)) := by
  have pick : (Sentinels.Symbolic.entry n t).data=t := by cases n <;> rfl
  simp only [cluster,List.flatMap_append,List.flatMap_cons,pick]
  exact List.perm_append_comm_assoc ..

theorem contexts_nodes (c : Config) (x : Leaf)
    {ok : Tier (height+1) → Prop} (well : Well (height+1) ok parent.2.dir) (y : Tier (height+1)) :
    let z := Carry.child c x (height+1) parent
    let up := updatedParent c x height parent y
    ∃siblings,
      (nodes (height+2) parent).Perm (parent.1::(nodes (height+1) z++siblings)) ∧
      (nodes (height+2) up).Perm (parent.1::(nodes (height+1) y++siblings)) ∧
      ∀e∈up.2.dir.items,e=Sentinels.Symbolic.entry (height+1) y ∨
        (e∈parent.2.dir.items ∧ ∀i∈nodes (height+1) e.data,i∈siblings) := by
  obtain ⟨ls,rs,prior_,after_⟩ := contexts c x (t:=parent) well
  let up := updatedParent c x height parent y
  have next : up.2.dir.items=ls++Sentinels.Symbolic.entry (height+1) y::rs :=
    after_ (.tip (Sentinels.Symbolic.entry (height+1) y))
  refine ⟨cluster (height+1) (ls++rs),?_,?_,?_⟩
  · rw [nodes,prior_]
    exact List.Perm.cons _ (cluster_middle ls rs _)
  · change (nodes (height+2) up).Perm _
    rw [nodes,next]
    exact List.Perm.cons _ (cluster_middle ls rs _)
  intro e he
  rw [next] at he
  simp only [List.mem_append,List.mem_cons] at he
  rcases show e=Sentinels.Symbolic.entry (height+1) y ∨ e∈ls++rs from by
    simp only [List.mem_append];tauto with rfl|mem
  · exact Or.inl rfl
  right
  refine ⟨?_,fun i hi => List.mem_flatMap.mpr ⟨e,mem,hi⟩⟩
  rw [prior_]
  simp only [List.mem_append,List.mem_cons] at mem ⊢
  tauto

theorem bottom_nodes (checked : Checked c epoch z) (room : z.2.arity<2*degree c.exponent)
    (fit_ : fixed c epoch x z o=.one l) :
    (nodes 1 (z.1,l)).Perm ((epoch.tree.fresh+1)::nodes 1 z) := by
  obtain ⟨ls,rs,prior_,after_⟩ := contexts c x (t:=z) checked.members
  let a := Sentinels.Symbolic.entry 0 (one epoch c x z o)
  let b := Sentinels.Symbolic.entry 0 (two epoch c x z o)
  have next : l.dir.items=ls++a::b::rs := by
    have seq : (Sentinels.Symbolic.Page.close (site c x z).path
        (Sentinels.Symbolic.Page.link (.tip a) (.tip b))).ret.items=ls++a::b::rs :=
      after_ (.link (.tip a) (.tip b))
    have nonempty : ls++a::b::rs≠[] := by simp
    simp only [fixed,Sentinels.Symbolic.Store.repair,room,↓reduceIte,BTree.Growth.one.injEq] at fit_
    subst l
    rw [pack_items,collect_items,List.append_nil,seq,ite_eq_right nonempty]
  have old_ : (nodes 1 z).Perm (z.1::(site c x z).entry.data.1::cluster 0 (ls++rs)) := by
    rw [nodes,prior_]
    exact List.Perm.cons _ (cluster_middle ls rs _)
  have new_ : (nodes 1 (z.1,l)).Perm
      (z.1::(one epoch c x z o).1::(two epoch c x z o).1::cluster 0 (ls++rs)) := by
    rw [nodes]
    change (z.1::cluster 0 l.dir.items).Perm _
    rw [next]
    exact List.Perm.cons _ ((cluster_middle ls (b::rs) _).trans
      (List.Perm.cons _ (cluster_middle ls rs _)))
  refine new_.trans (List.Perm.trans ?_ (List.Perm.cons _ old_.symm))
  unfold one two
  split
  · exact List.Perm.swap ..
  · exact (List.Perm.cons _ (List.Perm.swap ..)).trans (List.Perm.swap ..)

end SymbolicPath

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
