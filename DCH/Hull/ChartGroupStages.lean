module

public import DCH.Hull.ChartGroupHeader
public import DCH.Parametric.LiftFrame
import Mathlib.Tactic

/-! Match every promotion to the header visited by readJournal. The
aggregate bound includes preparation, the primary joins and queue
reclamation at each level. It excludes stream publication. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical

open Arena (front)
open Kinetic.Tournament
variable {j h : ℕ} {m k z frame : Rows 6} {a b c : ℕ} {ids js : List ℕ}

variable {xs ys zs : List Cell} {x y : Cell} {s t : Mem} {u : Item}

variable {d : Slot.Table h} {xs' : List (Route h)} {r : Route h}
  {p : Slot.Payload} {roots : Route h → Slot.Payload}

open Outer Catalog
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {cache : Cache (Block rep) h} {bs : Buckets (Route h)}
  {seed out : Block rep} {event : Birth rep} {events : List (Birth rep)}

structure Visit (hs : Merger.Spec op rep φ C) (m : Rows 6) (d : Slot.Table h)
    (cache : Cache (Block rep) h) (j a : ℕ) (ids : List ℕ) (seed : Block rep)
    (event : Birth rep) (rs : List (Route h)) : Prop where
  header : Blocks.HeaderAt d.addr m a rs (front ids .nil)
  chain : Slot.Chain d.addr m rs
  inputs : event.inputs=seed::rs.map cache.get
  full : event.inputs.length=2^j
  valid : event.Valid hs

inductive Stages (hs : Merger.Spec op rep φ C) (m : Rows 6) (d : Slot.Table h)
    (cache : Cache (Block rep) h) (j : ℕ) :
    List ℕ → Block rep → List (Birth rep) → Block rep → List ℕ → List (Route h) → Prop
  | stop (ids : List ℕ) (seed : Block rep) : Stages hs m d cache j ids seed [] seed ids []
  | more {a : ℕ} {ids : List ℕ} {seed : Block rep} {e : Birth rep} {rs : List (Route h)}
      {es : List (Birth rep)} {out : Block rep} {js : List ℕ} {rest : List (Route h)}
      (visit_ : Visit hs m d cache j a ids seed e rs)
      (next : Stages hs m d cache j ids e.output es out js rest) :
      Stages hs m d cache j (a::ids) seed (e::es) out js (rs++rest)

def charge (hs : Merger.Spec op rep φ C) (e : Birth rep) :=
  (group (BlockState.primary hs) e.inputs).time+53*e.inputs.length

theorem stages (hs : Merger.Spec op rep φ C) (cache : Cache (Block rep) h)
    (seed : Block rep) (j lev : ℕ) (tab : Blocks.Table d.addr m ids bs)
    (chains : Slot.Batch.Lists d.addr m bs)
    (norm : DCH.Blocks.normalized (2^j) (bs.map List.length))
    (ok : Apart (BlockState.primary hs) (seed::(rankData cache.get bs).flatten)) :
    let q := readJournal hs (2^j) lev cache seed bs
    Stages hs m d cache j ids seed q.result.steps q.result.final (ids.drop q.selection.levels)
        q.selection.retired ∧
      (q.result.steps.map (charge hs)).sum≤54*q.result.work := by
  induction tab generalizing seed lev with
  | empty => exact ⟨.stop _ _,Nat.zero_le _⟩
  | @cons a rs ids bs hdr rest ih =>
    by_cases small : rs.length+1<2^j
    · simp only [readJournal,ite_eq_left small,List.drop_zero]
      exact ⟨.stop _ _,Nat.zero_le _⟩
    let P := BlockState.primary hs
    let src := seed::rs.map cache.get
    let v := group P src
    let e : Birth rep := ⟨lev+1,src,(streams src).ret,v.ret,(envelopeStream v.ret).ret⟩
    have sep : Apart P (src++(rankData cache.get bs).flatten) := ok
    have dis := (List.pairwise_append.mp sep).1
    have size : src.length=2^j := by
      have bound := norm rs.length (.head _)
      simp [src];omega
    have vis : Visit hs m d cache j a ids seed e rs :=
      ⟨hdr,chains _ (.head _),rfl,size,rfl,dis,(streams_ok src).1,(envelope_ok v.ret).1,
        (group_union P src dis).trans (selected_union hs src).symm⟩

    obtain ⟨tail,cost⟩ := ih v.ret (lev+1) (fun _ hit => chains _ (.tail _ hit))
      (fun _ hit => norm _ (.tail _ hit)) (union_separate P src _ sep)
    simp only [readJournal,ite_eq_right small,List.drop_succ_cons,List.map_cons,List.sum_cons]
    refine ⟨.more vis tail,?_⟩
    let next := readJournal hs (2^j) (lev+1) cache v.ret bs
    change (next.result.steps.map (charge hs)).sum≤54*next.result.work at cost
    change v.time+53*src.length+(next.result.steps.map (charge hs)).sum≤54*(v.time+next.result.work+
      (streams src).time+(envelopeStream v.ret).time+(h+4)*rs.length+4)
    have count : src.length=rs.length+1 := by simp [src]
    rw [Nat.add_mul]
    omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group
