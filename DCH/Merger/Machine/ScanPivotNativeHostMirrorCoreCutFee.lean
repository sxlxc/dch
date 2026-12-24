module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreEntry
public import DCH.Merger.Machine.ClippedStitchFinish
public import DCH.Merger.Machine.ClippedWingRoof
import Mathlib.Tactic

/-! Charge both local scans and both release loops in Apply Shortcuts. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace Zig.Port.Host
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {tick : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}
variable {name : Point → ℕ} {stop head_ : ℕ}

open PaperReplace PaperReplace.Direct
variable {c : Specialized.Setting} {v₀ : Labelled.Manager c.inner}
  {out : CallResult (Labelled.Manager c.inner)} {ρ : ℕ → ℕ} {key : Point → ℕ}
local notation "src_" => (c.outer.pad I)
local notation "code_" => (c.code.paint ∅ (c.outer.pad I))
local notation "pad_" => (c.inner.pad v₀.core.raw.inputs)
local notation "heap_" => (v₀.core.raw.store.source.heap)
local notation "ref_" => (address c v₀ I)
local notation "link_" => (ρ ∘ address c v₀ I)
local notation "before_" => (c.outer.inner.left)
local notation "after_" => (c.outer.inner.right)

variable {endA endB prev cur : Word}

namespace Zip
variable {f : File}

local notation "end_" => (rimStop c d)
local notation "rim_" => (rimSide c d)
local notation "peer_" => (ρ ∘ peer c v₀ d)
local notation "base_" => (ρ ∘ source c v₀ d)
local notation "shell_" => (shell w.heap d loc)
local notation "file_" => (File.mk shell_ peer_ base_ loc link_)

local notation "codeNext_" => (out.state.core.raw.store.source.heap)
local notation "next_" => (address c out.state (I.replace d p L))
local notation "oldLink_" => (ρ ∘ address c v₀ I)
local notation "newLink_" => (ρ ∘ address c out.state (I.replace d p L))
local notation "freshName_" => (Tie.Book.extend v₀.book.next name (I.report (I.replace d p L)))

variable {raw : CallResult (Bordered.State c.inner)}
local notation "raw_" => Operations.replace (Bordered.ops c.inner) v₀.core.raw d (ref_ p) (L.map (c.code.cell ∅ d))

variable {P₀ : Routine 10 9} {K work peak : ℕ} {m₀ : Local}

namespace Mirror
open HeapFrame (Names)
variable {φ : Names}

open BridgeCode.Capture
variable {chains : Bool → List Cell} {room : Point → Bool → ℕ} {slots : Bool → Point → Bool → Option ℕ}
variable {W : SourceImage I} {entry after : Mem}

local notation "hidden_" => (v₀.core.raw.store.source)
local notation "tip_" => (c.code.top (c.outer.pad I) ∅ p)
local notation "data_" => (L.map (c.code.cell ∅ d))
local notation "bound_" => (φ (address c v₀ I p))

variable {α : Fin 185 → Word} {β : Fin 3 → Word} {P₁ : Routine 192 9}

local notation "al_" => (W.A.map (cell φ))
local notation "br_" => (W.B.map (cell φ))
local notation "home_" => (φ W.root)
local notation "lh_" => (φ W.l)
local notation "rh_" => (φ W.r)
local notation "handles_" => (book φ W)
local notation "inc_" => (incidences φ W.slots)
local notation "pre_" => (roomsAt φ W)

variable {δ : Tie.Dust} {caller : Mem}

namespace Core

open ClippedLookup Overlay ApplyShortcuts SpliceView

local notation "initial_" => List.toFinset (Inputs.side I d)
local notation "fixed_" => List.toFinset (Inputs.side I (!d))
local notation "nextSide_" => List.toFinset (Inputs.side (Inputs.replace I d p L) d)
local notation "occupied_" => (footprint home_ lh_ rh_ al_ br_ handles_)
variable {H : Finset Shortcut} {marks : List MarkedVertex}

/-- Neither numerical scan can lengthen the sample stream. -/
theorem length_after (xs : List Point) : (Scan.build xs).1.length ≤ xs.length := by
  let rows := xs.map (fun x => ((0:ℕ),x))
  have data : rows.map Prod.snd=xs := by simp [rows,List.map_map]
  have eq := HullScan.roll_reverse rows
  rw [data] at eq
  have sub := (HullScan.roll_sublist rows.reverse []).length_le
  rw [←eq]
  simpa only [List.length_map,List.length_append,List.length_reverse,List.length_nil,rows,Nat.add_zero] using sub

theorem cut_counts (cur : ApplyShortcuts.Cursor) (L : List Point) (left right mid : List Point)
    (split : (Scan.build (left.head?.toList++(apply cur L).roof++right.head?.toList)).1=
      left.head?.toList++mid++right.head?.toList) :
    let changed := apply cur L
    let raw := allCutSamples changed.window
    let second := left.head?.toList++changed.roof++right.head?.toList
    raw.length≤3*(L.length+2) ∧ changed.roof.length≤3*(L.length+2) ∧
      second.length≤3*(L.length+2)+2 ∧ mid.length≤3*(L.length+2) := by
  have small (l : List Point) : l.head?.toList.length≤1 := by cases l <;> simp
  have count := samples_length (apply cur L).window
  have width : (apply cur L).window.length≤L.length+2 := by
    simpa only [apply,List.length_map] using (show (cur.view L).patch.length≤L.length+2 from (cur.view L).patch_length)
  have first : (apply cur L).roof.length ≤ (allCutSamples (apply cur L).window).length := length_after _
  have second := length_after (left.head?.toList++(apply cur L).roof++right.head?.toList)
  rw [split] at second
  have l₁ := small left
  have l₂ := small right
  simp only [List.length_append] at second ⊢
  omega

def cut (d : Bool) : Routine 192 9 := .seq 5 (boundedRoof d) finishWindow

def invoice (d : Bool) (n a b c r : ℕ) : ℕ := 297+roofWork d n+1+finishWork a b c r

theorem invoice_le {a b q r n N : ℕ} (d : Bool) (ha : a≤n) (hb : b≤n) (hq : q≤n+2) (hr : r≤n) :
    invoice d N a b q r ≤ invoice d N n n (n+2) n := by
  simp only [invoice,finishWork,stitchWork,copyWork,joinWork,wireCost,passWork,reclaimCost]
  gcongr

def quota (d : Bool) (n : ℕ) : ℕ :=
  let u := 3*(n+2)
  invoice d n u u (u+2) u

theorem quota_add (d : Bool) (n : ℕ) : quota d (n+1)+quota d 0=quota d n+quota d 1 := by
  simp only [quota,invoice,roofWork,bufferWork,finishWork,stitchWork,copyWork,joinWork,wireCost,
    passWork,reclaimCost,Nat.mul_add,Nat.mul_zero,Nat.mul_one]
  omega

def cuttingRate := quota false 0+quota false 1+quota true 0+quota true 1

theorem quota_bound (d : Bool) (n : ℕ) : quota d n ≤ cuttingRate*(1+n) := by
  induction n with
  | zero => cases d <;> simp only [cuttingRate,Nat.add_zero,Nat.mul_one] <;> omega
  | succ n ih =>
    have add := quota_add d n
    have rate : quota d 1 ≤ cuttingRate := by cases d <;> unfold cuttingRate <;> omega
    rw [←Nat.add_assoc,Nat.mul_add cuttingRate (1+n),Nat.mul_one]
    omega

end Core

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
