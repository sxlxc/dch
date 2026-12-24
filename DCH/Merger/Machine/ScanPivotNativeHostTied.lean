module

public import DCH.Merger.Machine.ScanPivotNativeHostPair
import Mathlib.Tactic

/-! The zip changes precisely two words per inserted point. Source links, old payloads, and unrelated rows are framed. -/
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

variable {endA endB prev cur : Word}

namespace Zip
variable {f : File}

structure Tied (h k : Storage) (f : File) (arc : List Point) : Prop where
  keys : k.keys=h.keys
  frame : ∀i j,(j≠2 ∨ i∉arc.map f.base) → (j≠7 ∨ i∉arc.map f.user) →
    FingerTree.Code.read k i j=FingerTree.Code.read h i j
  front : ∀q∈arc,FingerTree.Code.read k (f.base q) 2=some (.ptr (f.user q))
  back : Back k f.ref f.user arc

theorem Tied.one (row : Row f h q) : Tied h (write f h q) f [q] := by
  have key : f.user q∈(setField h (f.base q) 2 (.ptr (f.user q))).keys := by
    rw [set_keys];exact row.handle_live
  refine ⟨by simp [write,set_keys],?_,?_,?_⟩
  · intro i j a b
    simp only [List.map_cons,List.map_nil,List.mem_singleton] at a b
    rcases a with a|a <;> rcases b with b|b <;>
      simp [write,set_read key,set_read row.base_live,a,b]
  · intro x hx;obtain rfl := List.mem_singleton.mp hx
    simp [write,set_read key,set_read row.base_live]
  intro x hx;obtain rfl := List.mem_singleton.mp hx
  simp [write,set_read key]

theorem Tied.cons {g : Storage} (one : Tied h k f [q]) (tail : Tied k g f arc)
    (base : f.base q∉arc.map f.base) (user : f.user q∉arc.map f.user) :
    Tied h g f (q::arc) := by
  refine ⟨tail.keys.trans one.keys,?_,?_,?_⟩
  · intro i j front back
    rw [List.map_cons,List.mem_cons,not_or] at front back
    rw [tail.frame _ _ (front.imp_right And.right) (back.imp_right And.right)]
    apply one.frame <;> simp only [List.map_cons,List.map_nil,List.mem_singleton] <;> tauto
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|m
    · rw [tail.frame _ _ (.inr base) (.inl (by decide))];exact one.front _ List.mem_cons_self
    exact tail.front _ m
  intro x hx
  rcases List.mem_cons.mp hx with rfl|m
  · rw [tail.frame _ _ (.inl (by decide)) (.inr user)];exact one.back _ List.mem_cons_self
  exact tail.back _ m

theorem Tied.off (e : Tied h k f arc) (live : i∈h.keys)
    (front : i∉arc.map f.base) (back : i∉arc.map f.user) : k.lookup i=h.lookup i := by
  obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp live))
  have key : i∈k.keys := e.keys ▸ live
  obtain ⟨u,here⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp key))
  have eq : u=row := funext fun j => by
    simpa [FingerTree.Code.read,here,lk] using e.frame i j (.inr front) (.inr back)
  rw [here,lk,eq]

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
