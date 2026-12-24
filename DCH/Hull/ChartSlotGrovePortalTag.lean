module

public import DCH.Hull.ChartSlotGrovePortalScope
import Mathlib.Tactic

/-! Identify sibling rows by their stored point. A nonempty level is identified by the point at its head, and the count field distinguishes it from an occurrence or handle. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ}


namespace Prepare
open JoinDelete.Physical.ForkPath (Packet)
open Merger.Physical (head Chain)
open JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Trim (Receipt)

variable {v : Layer hs ranks d p H} {s t u : Store 16 9} {skipped : List Point} {loc : Point → ℕ}

open SingletonEdit.Upper (side)
open JoinDelete.Physical.ReplyCopy (Passed)
variable {b : Store 16 9} {name : Point → ℕ}

local notation "report_" => (packet v.lines p)
local notation "input_" => (packet v.chosen.lines p)

open SingletonEdit (Counted)
open SingletonEdit.Upper (scope)
open SingletonEdit.Patch (Installed)
open Merger.Physical.SourceSplice (build_chain Chain.hasPayload firstWord ptr headAddr)
open Merger.Physical.SharedHandle (base_copy)

variable {pre post Xs Ys : List Merger.Physical.Cell} {ls : List Point}


variable {Y E F : List Merger.Physical.Cell} {pt : Point}

open Merger.Physical.SharedHandle.Retained (read_live)

open Merger.Physical (Base)
open JoinDelete.Physical.JoinVisibility (HullList)
open JoinDelete.Physical.JoinFork (extends_mem)
open Merger.Physical.SourceSplice (Extends.read)

def PayloadAt (H : Rows 9) (i : ℕ) (pt : Point) :=
  ∃b,Wire.word H i 0=some (.ptr b) ∧ Wire.word H b 0=some (.scalar pt.1) ∧
    Wire.word H b 1=some (.scalar pt.2)

def TaggedRow (H : Rows 9) (i : ℕ) (pt : Point) :=
  PayloadAt H i pt ∨
    (∃n : ℕ,Wire.word H i 2=some (.scalar n)) ∧
    ∃k,Wire.word H i 1=some (.ptr k) ∧ PayloadAt H k pt

theorem PayloadAt.unique {a : Point} (one : PayloadAt H i pt) (two : PayloadAt H i a) : pt=a := by
  obtain ⟨b,ptr,x,y⟩ := one
  obtain ⟨c,addr,u,v⟩ := two
  obtain rfl := Word.ptr.inj (Option.some.inj (ptr.symm.trans addr))
  exact Prod.ext (Word.scalar.inj (Option.some.inj (x.symm.trans u)))
    (Word.scalar.inj (Option.some.inj (y.symm.trans v)))

theorem PayloadAt.more (one : PayloadAt H i pt) (ex : Extends H K) : PayloadAt K i pt := by
  obtain ⟨b,ptr,x,y⟩ := one
  exact ⟨b,Merger.Physical.SourceSplice.Extends.read ex ptr,Merger.Physical.SourceSplice.Extends.read ex x,Merger.Physical.SourceSplice.Extends.read ex y⟩

theorem chain_payload (ch : Merger.Physical.Chain H 1 X) (hx : x∈X) :
    PayloadAt H x.addr x.point := by
  obtain ⟨ptr,r,rd,a,b⟩ := Merger.Physical.SourceSplice.Chain.hasPayload ch hx
  exact ⟨_,ptr,Option.map_eq_some_iff.mpr ⟨_,rd,a⟩,Option.map_eq_some_iff.mpr ⟨_,rd,b⟩⟩

theorem TaggedRow.live (one : TaggedRow H i pt) : i∈H.keys := by
  rcases one with ⟨_,ptr,_⟩|⟨⟨_,len⟩,_⟩
  · exact read_live ptr
  · exact read_live len

theorem TaggedRow.more (one : TaggedRow H i pt) (ex : Extends H K) : TaggedRow K i pt := by
  rcases one with tagged|⟨⟨n,len⟩,j,ptr,cell⟩
  · exact .inl (tagged.more ex)
  exact .inr ⟨⟨n,Merger.Physical.SourceSplice.Extends.read ex len⟩,j,Merger.Physical.SourceSplice.Extends.read ex ptr,cell.more ex⟩

theorem TaggedRow.header (th : Thread H node X) (count : Wire.word H node 2=some (.scalar X.length))
    (hx : x∈X) : ∃y∈X,TaggedRow H node y.point := by
  cases X with
  | nil => cases hx
  | cons y ys =>
    exact ⟨y,List.mem_cons_self,.inr ⟨⟨_,count⟩,y.addr,Wire.thread_head th,
      chain_payload th.cells List.mem_cons_self⟩⟩

def Spare (H K : Rows 9) (S : Finset Point) :=
  ∀q,q∉S → ∀i,TaggedRow H i q → ∀f : Fin 9,f≠6 → Wire.word K i f=Wire.word H i f

structure Clear (H K : Rows 9) (S : Finset Point) : Prop where
  same : ∀q∈S,∀i,TaggedRow H i q → ∀f : Fin 9,f≠6 → Wire.word K i f=Wire.word H i f
  point : ∀x,Base H x → Base K x

theorem Clear.restrict (clean : Clear H K S) (prior : Extends J H) (smaller : T⊆S) :
    Clear J K T := by
  refine ⟨?_,?_⟩
  · intro q hq i hi f ne
    obtain ⟨a,rd⟩ := Finmap.mem_iff.mp hi.live
    exact (clean.same _ (smaller hq) i (hi.more prior) _ ne).trans
      (congrArg (Option.map (fun u : Fin 9 → Word => u f)) ((prior _ _ rd).trans rd.symm))
  rintro x ⟨a,rd,xx,yy⟩
  exact clean.point _ ⟨_,prior _ _ rd,xx,yy⟩

theorem Clear.later (clean : Clear H K S) (prior : Extends H D) (next : Future L D K J) :
    Clear H J S := by
  refine ⟨?_,fun _ h => next.point _ (clean.point _ h)⟩
  intro q hq i hi f ne
  have eq := clean.same _ hq i hi f ne
  obtain ⟨a,rd⟩ := Finmap.mem_iff.mp hi.live
  have live : Wire.word K i f=some (a f) := eq.trans (Option.map_eq_some_iff.mpr ⟨_,rd,rfl⟩)
  exact (next.same i ⟨read_live live,fun _ => extends_mem prior hi.live⟩ f).trans eq

theorem in_hull (hull : HullList d H S X) (hx : x∈X) : x.point∈S := by
  have hit : x.point∈UpperChain S := by rw [←hull.points];exact List.mem_map_of_mem hx
  exact upperVertices_subset _ (mem_upperChain.mp hit)

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
