module

public import DCH.Hull.ChartGroupNativeDescriptor
import Mathlib.Tactic

/-! Each saved promotion describes all its input roots in order, the
output root, and the exact retired and newly published upper chains. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical


open Slot.Primary (Root Present)
open Merger.Physical (Extends)
open JoinDelete.Physical.JoinFork (twoLevels)
open Outer (Block)
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J L : Rows 9} {a b i : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {x y root : Cell} {xs ys zs : List Cell} {l r out : Block rep} {bs : List (Block rep)}

variable {m k : Rows 6} {e : RecordFields.Extra 3}
  {s : Group.Mem} {p : Slot.Payload}

open Kinetic.Tournament
variable {h j : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}

open Arena (front)
variable {js : List ℕ} {events : List (Outer.Birth rep)} {stop_ history : Word}

def PointsTo (d : JoinDelete.Physical.Directory) (H : Rows 9) (w : Word) (l : Block rep) :=
  Present l ∧ Nonempty (Root d H l.lines w)

theorem PointsTo.more (q : PointsTo d H w l) (ext : Extends H J) : PointsTo d J w l := by
  obtain ⟨p,⟨root⟩⟩ := q
  exact ⟨p,⟨root.move ext (fun _ _ => rfl)⟩⟩

def Rank (d : JoinDelete.Physical.Directory) (H : Rows 9) : Word → List (Block rep) → Prop
  | w,[] => w=.nil
  | w,l::bs =>
    ∃i v,w=.ptr i ∧ H.lookup i=some v ∧ PointsTo d H (v 2) l ∧ Rank d H (v 0) bs

theorem Rank.more (q : Rank d H w bs) (ext : Extends H J) : Rank d J w bs := by
  induction bs generalizing w with
  | nil => exact q
  | cons x xs ih =>
    obtain ⟨i,v,rfl,rd,ptr,tail⟩ := q
    exact ⟨i,v,rfl,ext _ _ rd,ptr.more ext,ih tail⟩

theorem Over.lookup (old : Over m H) {row : Slot.Row} (rd : m.lookup i=some row) :
    ∃v,H.lookup i=some v ∧ low v=row := by
  have eq := (old _ (Finmap.mem_of_lookup_eq_some rd)).trans rd
  rw [project_lookup] at eq
  exact Option.map_eq_some_iff.mp eq

theorem rank_of (old : Over m H) (chain : Slot.Chain tab.addr m rs)
    (entries : ∀r∈rs,Live d H (content m tab r) (cache.get r)) :
    Rank d H (Slot.first tab.addr rs) (rs.map cache.get) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨⟨row,rd,link⟩,tail⟩ := chain
    obtain ⟨v,hit,rfl⟩ := old.lookup rd
    have live := entries r (.head _)
    simp only [content,rd,Option.getD_some] at live
    have next : v 0=Slot.first tab.addr rs := link
    exact ⟨_,_,rfl,hit,live,next.symm ▸ ih tail (fun _ hm => entries _ (.tail _ hm))⟩

structure ItemAt (hs : Merger.Spec op rep φ C) (d : JoinDelete.Physical.Directory)
    (H : Rows 9) (item : Outer.Birth rep) (prev now : Word) : Prop where
  proper : item.Valid hs
  stored : ∃i hdr src dest first x xs,now=.ptr i ∧
    H.lookup i=some (entry prev hdr src dest first) ∧ item.inputs=x::xs ∧
    PointsTo d H src x ∧ Rank d H first xs ∧ PointsTo d H dest item.output

theorem ItemAt.more (q : ItemAt hs d H event history w) (ext : Extends H J) :
    ItemAt hs d J event history w := by
  obtain ⟨i,hdr,src,dest,first,x,xs,rfl,hit,inputs,start,rest,result⟩ := q.stored
  exact ⟨q.proper,i,hdr,src,dest,first,x,xs,rfl,ext _ _ hit,inputs,start.more ext,
    rest.more ext,result.more ext⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
