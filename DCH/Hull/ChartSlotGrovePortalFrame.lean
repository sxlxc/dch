module

public import DCH.Hull.ChartSlotGrovePortalEnd
import Mathlib.Tactic

/-! State exactly which heap reads a future parent must preserve. Coordinates are shared by all mergers, while a parent can change its own private rows. -/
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

variable {c : Store 16 9}
open Wire (Scanned)
open ReturnLinks (Paired)
variable (done_ : Patched v w s u t X Y loc name A B E F K)
    (res : Resolved v w s u skipped) (scan : Scanned t.heap c.heap (X++Y))

open Operand (Below)
open Operand.Index (Left Right Preserved)
variable {Z : List Merger.Physical.Cell}


open Merger.Physical (Base)

variable {R : ℕ → Prop}

structure Agrees (R : ℕ → Prop) (H J : Rows 9) : Prop where
  same : ∀i,R i → ∀f,Wire.word J i f=Wire.word H i f
  point : ∀x,Base H x → Base J x

def Region (H D : Rows 9) (i : ℕ) := i∈H.keys → i∈D.keys

def LocalPaths (d : JoinDelete.Physical.Directory) (H D K : Rows 9) (node : ℕ) :=
  ∀X,Thread K node X → ∀J,Agrees (fun i => i∈K.keys ∧ Region H D i) K J → Reachable d J node X

def Footprint (v : Layer hs ranks d p H) (entry : Rows 9) (i : ℕ) :=
  i∈entry.keys → i∈v.pair.issued.ownedRows

theorem Agrees.mono {R' : ℕ → Prop} (copy : Agrees R H J)
    (weak : ∀i,R' i → R i) : Agrees R' H J :=
  ⟨fun _ h => copy.same _ (weak _ h),copy.point⟩

theorem Agrees.trans (first : Agrees R H J) (next : Agrees R J K) : Agrees R H K :=
  ⟨fun i hi f => (next.same i hi f).trans (first.same i hi f),
    fun _ hx => next.point _ (first.point _ hx)⟩

theorem Agrees.thread (copy : Agrees R H J)
    (th : Thread H node X) (inside : ∀i∈scope node X,R i) : Thread J node X := by
  refine ⟨th.forward.copy (fun _ hi => copy.same _ (inside _ hi) _),
    th.backward.copy (fun _ hi => copy.same _ (inside _ (by
      simpa only [scope,List.mem_cons,List.mem_reverse] using hi)) _),th.unique,?_⟩
  apply copied_chain th.cells (fun _ hi => copy.same _ (inside _ (.tail _ hi)))
  intro x hx f hf
  obtain ⟨a,rd,xx,yy⟩ := (Merger.Physical.SourceSplice.Chain.hasPayload th.cells hx).2
  obtain ⟨b,at_,xx',yy'⟩ := copy.point x ⟨a,rd,xx,yy⟩
  rcases hf with rfl|rfl <;> simp [Wire.word,FingerTree.Code.read,at_,rd,xx,yy,xx',yy']

theorem Agrees.level (copy : Agrees R H J)
    (level : OverLevel H node X) (inside : ∀i∈scope node X,R i) : OverLevel J node X := by
  have th := copy.thread level.1 inside
  have fields (x) (hx : x∈X) : Wire.word J x.addr 2=some (.ptr node) :=
    (copy.same _ (inside _ (.tail _ (List.mem_map_of_mem hx))) 2).trans (level.2 _ hx).1.level
  refine ⟨th,fun x hx => ⟨Wire.current th.cells fields hx,?_⟩⟩
  obtain ⟨_,⟨_,n,cnt⟩⟩ := level.2 _ hx
  refine ⟨?_,n,(copy.same _ (inside _ List.mem_cons_self) _).trans cnt⟩
  cases X with
  | nil => cases hx
  | cons y ys =>
    exact ⟨y.addr,y.base,Wire.thread_head th,Wire.current th.cells fields List.mem_cons_self⟩

theorem Agrees.localLevel (copy : Agrees (fun i => i∈H.keys ∧ R i) H J)
    (level : OverLevel H node X) (inside : ∀i∈scope node X,R i) : OverLevel J node X := by
  refine copy.level level ?_
  intro i hi
  refine ⟨?_,inside i hi⟩
  rcases List.mem_cons.mp hi with rfl|m
  · exact read_live level.1.forward.1
  exact level.1.cells.live _ m

theorem Agrees.field (copy : Agrees (fun i => i∈H.keys ∧ R i) H J) (inside : R i)
    {f : Fin 9} {val : Word} (read : Wire.word H i f=some val) : Wire.word J i f=some val :=
  (copy.same i ⟨read_live read,inside⟩ f).trans read

theorem Agrees.coord (copy : Agrees R H J)
    {a b : ℝ} (x : Wire.word H i 0=some (.scalar a)) (y : Wire.word H i 1=some (.scalar b)) :
    Wire.word J i 0=some (.scalar a) := by
  obtain ⟨r,rd,xx⟩ := Option.map_eq_some_iff.mp x
  have pt : Base H ⟨0,i,(a,b)⟩ := ⟨r,rd,xx,by simpa [Wire.word,FingerTree.Code.read,rd] using y⟩
  obtain ⟨u,lk,e,_⟩ := copy.point _ pt
  exact Option.map_eq_some_iff.mpr ⟨_,lk,e⟩

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
