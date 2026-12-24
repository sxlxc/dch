module

public import DCH.Merger.Machine.ScanPivotNativeMemoReuse
public import DCH.Merger.Machine.ScanPivotNativeMemoSeek
import Mathlib.Tactic

/-! The physical cache uses one word per existing handle. Its footprint and frame prove that populating and invalidating the cache never allocates, changes a source, or touches any client row. -/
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

namespace Zig.Memo
open March Trim
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool}

variable {f : Mate} {j : ℕ}

structure Table (h : Storage) (J : Inputs) (loc : Point → ℕ) (f : Mate) : Prop where
  keys : Set.InjOn loc (J.points : Set Point)
  row : ∀x∈J.points,FingerTree.Code.read h (loc x) 7=some (Publish.encode loc (f x))

structure Writes (h k : Storage) (J : Inputs) (loc : Point → ℕ) : Prop where
  size : k.keys=h.keys
  frame : ∀i u,u≠7 → FingerTree.Code.read k i u=FingerTree.Code.read h i u
  outside : ∀i,(∀x∈J.points,i≠loc x) → k.lookup i=h.lookup i

theorem Writes.refl (h : Storage) : Writes h h J loc := ⟨rfl,by intros;rfl,by intros;rfl⟩

theorem Writes.trans {h' : Storage} (a : Writes h k J loc) (b : Writes k h' J loc) :
    Writes h h' J loc :=
  ⟨b.size.trans a.size,fun _ _ ne => (b.frame _ _ ne).trans (a.frame _ _ ne),
    fun _ off => (b.outside _ off).trans (a.outside _ off)⟩

theorem Writes.field {value : Word} (live : loc x∈h.keys) (hit : x∈J.points) :
    Writes h (setField h (loc x) 7 value) J loc := by
  refine ⟨set_keys ..,fun i u ne => ?_,fun i out => ?_⟩
  · simp [set_read live,ne]
  · simp only [setField]
    split
    · rfl
    · simp [Finmap.lookup_insert_of_ne,out x hit]

theorem Table.live (tab : Table h J loc f) (hit : x∈J.points) : loc x∈h.keys :=
  Retained.read_live (tab.row _ hit)

theorem Table.put (tab : Table h J loc f) (hit : x∈J.points) (o : Option Point) :
    Table (setField h (loc x) 7 (Publish.encode loc o)) J loc (Function.update f x o) := by
  refine ⟨tab.keys,?_⟩
  intro q hq
  by_cases eq : q=x
  · subst q;simp [set_read (tab.live hit)]
  · have ne : loc q≠loc x := fun same => eq (tab.keys hq hit same)
    simp [set_read (tab.live hit),ne,eq,tab.row _ hq]

theorem Writes.source (a : Writes h k J loc) :
    PaperReplace.SourceFrame h k dir l r A B start := by
  have ok (i : ℕ) (u : Fin 9) (safe : u≠7) (x : Word) (rd : FingerTree.Code.read h i u=some x) :=
    (a.frame _ _ safe).trans rd
  constructor <;> intro i _ u hu <;> apply ok <;> fin_cases u <;> first | decide | simp at hu

theorem Writes.snapshot (a : Writes w.heap k target_ loc)
    (snap : Snapshot D h w dir l r A B I d p L left right loc) :
    Snapshot D h ⟨w.regs,k⟩ dir l r A B I d p L left right loc := by
  refine ⟨PaperReplace.SourceFrame.staged snap.staged a.source,snap.bases,snap.old,snap.now,
    snap.guards,snap.incoming,snap.nil_,snap.lo,snap.hi,?_,?_⟩
  · intro q hq live u hu
    exact (a.frame _ _ (by rcases hu with rfl|rfl|rfl <;> decide)).trans (snap.keep _ hq live _ hu)
  · intro q hq hidden
    exact (a.frame _ _ (by decide)).trans (snap.blank _ hq hidden)

end Zig.Memo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
