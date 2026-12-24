module

public import DCH.Hull.ChartBucketRiseFinalize
import Mathlib.Tactic

/-! Account for both the resident insert and the actual history walk on
the entry catalog. An extended page registry does not change the
units used to price an overflow. -/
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


theorem carry (cont : Continuation c post q q' fb) (p : Packet.Catalog c epoch η) :
    ∃v : Packet.Catalog post epoch η,v.state.blocks=p.state.blocks ∧ v.state.shadow=p.state.shadow := by
  let post₀ := {post with point:=c.point,tag:=c.tag,exponent:=c.exponent}
  have same : post=post₀ := by unfold post₀;rw [←cont.point,←cont.tag,←cont.exponent]
  let w := p.state
  let v : Packet.Catalog post₀ epoch η :=
    ⟨⟨w.order,w.shadow,w.decoder,w.tag,w.state,w.point,w.activity,w.sound,w.domain,w.blocks,
      w.parts,w.few,w.ticket,w.published,w.pool,w.scope,w.injective,w.enrolled,w.good,w.rows⟩,
      fun i hi => p.registry i ((cont.line i).mp hi)⟩
  rw [same];exact ⟨v,rfl,rfl⟩

theorem current (cont : Continuation c post q q' fb) (logical : Packet.Current c epoch) :
    Packet.Current post epoch := by
  filter_upwards [logical] with η p
  exact ⟨(carry cont p.some).choose⟩

theorem start (logical : Stream.Legal c epoch ids ticket rs) : Packet.Current c epoch := by
  filter_upwards [logical] with η p
  exact ⟨p.choose.old⟩

def Charged (M : ℕ) (c post : Config) (epoch : Epoch) (x : Leaf) (m b : Fleet) (time fee : ℕ) :=
  ∀ᶠ η in PositiveLimit,∀p : Packet.Catalog c epoch η,Split.Separated p →
    let es := (Addressed.add (degree c.exponent) (x.value c.tag η) p.state.shadow.endpoints).ret.2
    time+post.potential b (Split.inserted c epoch x)≤c.potential m epoch+fee+
      (es.map (Split.weight p)).sum*Split.rate M c

theorem charge (made : PreparedEvent c post m b epoch x fb source frame h src ev)
    (bill : estimate M post epoch x b b' n) (large : 256≤c.exponent) (base : ℕ) :
    Charged M c post epoch x m b' (n+base) (base+62) := by
  have cont := made.cont
  filter_upwards [bill,Split.projected_events large epoch x] with η cost project
  intro p sep
  obtain ⟨v,bl,sh⟩ := carry cont p
  have more : Split.Separated v := by unfold Split.Separated;rw [bl];exact sep
  have paid := cost v more
  have events : (Split.changed c epoch x).events=[ev] := by
    have act := made.published.actual
    unfold Split.changed at act ⊢
    rw [cont.tag,cont.exponent] at act
    exact act
  have wt : Split.weight v=Split.weight p := by
    unfold Split.weight;rw [bl,sh,cont.exponent]
  have rate : Split.rate M post=Split.rate M c := by unfold Split.rate;rw [cont.exponent]
  dsimp only at paid ⊢
  rw [sameInserted cont,cont.exponent,cont.tag,sh,wt,rate,←project p] at paid
  rw [←project p]
  rw [events] at paid ⊢
  simp only [Split.realEvents,List.length_map,List.length_singleton] at paid ⊢
  have drop := made.potential
  omega

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
