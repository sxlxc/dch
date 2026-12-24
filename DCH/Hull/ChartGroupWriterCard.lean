module

public import DCH.Hull.ChartGroupWriterPush
import Mathlib.Tactic

/-! Access an upper-chain point from a six-field shell through its base and ticket row. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
open PointerMachine HeapFrame Parametric Kinetic IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Slot.Primary (Reg Work Program Text Packed)
open BucketMemory.Native.Historical (Preserves SideAt)
open Sentinels.Symbolic.RecordKeys (Row Key)
open Buckets (Config PairAt)
open scoped Classical

open Buckets.PairPage (mask mask_keep)
variable {A : Finset ℕ}
variable {m k frame z : Rows 6} {s t u : Work} {d : JoinDelete.Physical.Directory}
  {H : Rows 9} {mate : ℕ → ℕ} {i j a b : ℕ} {v : Fin 6 → Word} {c : Config} {fb : Row}
  {p r : Point} {ps xs ys : List Point} {w w' : Word} {ids : List ℕ} {xs' : List ℕ}

open Sentinels.Symbolic.RecordKeys.PageKeyMachine (PointAt)

/-- A point row doubles as an endpoint and as the handle for its
incidence record. The ticket exponent is already stored by the registry. -/
structure Card (c : Config) (m : Rows 6) (a : ℕ) (p : Point) : Prop where
  active : c.line (c.tag p)
  data : ∃v,m.lookup a=some v ∧ v 0=.scalar p.1 ∧ v 1=.scalar p.2 ∧
    v 2=.scalar (Row.ofPoint c.tag p).exponent ∧ v 3=.ptr (c.registry.nodes.address (.line (c.tag p)))

theorem Card.more (q : Card c m a p) (ext : Preserves m k) : Card c k a p := by
  obtain ⟨v,rd,info⟩ := q.data
  exact ⟨q.active,v,ext _ _ rd,info⟩

theorem Card.point (q : Card c m a p) :
    PointAt (Arena.project m) a (Row.ofPoint c.tag p) := by
  obtain ⟨v,rd,x,y,z,_⟩ := q.data
  unfold PointAt
  rw [Arena.project_lookup,rd,Option.map_some]
  exact ⟨_,rfl,x,y,z⟩

def PointsOn (A : Finset ℕ) (c : Config) (m : Rows 6) : Word → List Point → Prop
  | w,[] => w=.nil
  | w,p::ps => ∃i v b u a,w=.ptr i ∧ m.lookup i=some v ∧ v 0=.ptr b ∧
      m.lookup b=some u ∧ u 5=.ptr a ∧ Card c (mask m A) a p ∧ PointsOn A c m (v 1) ps

theorem PointsOn.more (q : PointsOn A c m w ps) (ext : Preserves m k) : PointsOn A c k w ps := by
  induction ps generalizing w with
  | nil => exact q
  | cons p ps ih =>
    obtain ⟨i,v,b,u,a,rfl,hit,base,rd,ptr,card,tail⟩ := q
    exact ⟨_,_,_,_,_,rfl,ext _ _ hit,base,ext _ _ rd,ptr,card.more (restrict A ext),ih tail⟩

def TaggedBaseOn (A : Finset ℕ) (c : Config) (m : Rows 6) (d : JoinDelete.Physical.Directory) (p : Point) :=
  ∃u a,m.lookup (d.base p)=some u ∧ u 5=.ptr a ∧ Card c (mask m A) a p

theorem of_stream (packed_ : Slot.Primary.Packed H m mate) (src : Native.Stream d H w ps)
    (known : ∀p∈ps,TaggedBaseOn A c m d p) : PointsOn A c m w ps := by
  induction ps generalizing w with
  | nil => exact src
  | cons p ps ih =>
    obtain ⟨i,v,rfl,hit,base,_,tail⟩ := src
    obtain ⟨row,rd,link⟩ := (packed_.at_ _ _ hit).low
    obtain ⟨u,a,ptr,to_,card⟩ := known _ (.head _)
    have zero : row 0=v 0 := link 0
    have step : row 1=v 1 := link 1
    exact ⟨_,_,_,_,_,rfl,rd,zero.trans base,ptr,to_,card,step.symm ▸ ih tail (fun _ mem => known _ (.tail _ mem))⟩

abbrev Points := PointsOn ∅
abbrev TaggedBase := TaggedBaseOn ∅

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
