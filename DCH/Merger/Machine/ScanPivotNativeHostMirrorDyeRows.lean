module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorDyeStep
import Mathlib.Tactic

/-! The packet walk writes only private base rows and the copied shells, so it leaves the caller's source thread, compact packet and descriptor room intact. -/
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

namespace Dye
open Perturb.Fixed
variable {δ : Tie.Dust} {a₀ a₁ : Mem}
variable {u₀ u₁ : Cell} {r₀ : Fin 9 → Word}

theorem tail_copy (pay : HasPayload h u₀) (chain : Chain h 1 xs)
    (off : u₀.addr∉xs.map Cell.addr)
    (frame : ∀i∈h.keys,i≠u₀.addr → k.lookup i=h.lookup i) :
    Chain k 1 xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨r,lk,data,next,base,tail⟩ := chain
    rw [List.map_cons,List.mem_cons,not_or] at off
    have diff := base_not_shell base pay
    obtain ⟨v,hv,x_,y_⟩ := base
    exact ⟨r,(frame x.addr (Finmap.mem_of_lookup_eq_some lk) (Ne.symm off.1)).trans lk,data,next,
      ⟨v,(frame x.base (Finmap.mem_of_lookup_eq_some hv) diff).trans hv,x_,y_⟩,ih tail off.2⟩

structure Dyed (δ : Tie.Dust) (d : Bool) (entry after : Mem) (xs ys : List Cell) : Prop where
  size : after.size=entry.size+xs.length
  chain : Chain after.heap 1 ys
  labels : ys.map Cell.point=(xs.map Cell.point).map (point δ d)
  shells : ys.map Cell.addr=xs.map Cell.addr
  fresh : ∀x∈ys,x.base∉entry.heap.keys
  blank : ∀x∈ys,FingerTree.Code.read after.heap x.addr 5=some .nil
  more : entry.heap.keys⊆after.heap.keys
  frame : ∀j∈entry.heap.keys,j∉xs.map Cell.addr → after.heap.lookup j=entry.heap.lookup j
  pivot_ : after.reg 0=entry.reg 0
  packet : after.reg 1=entry.reg 1

theorem Dyed.head_eq (dyed : Dyed δ d entry after xs ys) : head ys=head xs := by
  have eq := dyed.shells
  cases xs <;> cases ys <;> simp [head] at eq ⊢
  exact eq.1

theorem cons (first : Changed entry a₀ u₀ r₀ (point δ d u₀.point) (r₀ 1) i)
    (run : Dyed δ d a₀ after xs ys) (off : u₀.addr∉xs.map Cell.addr) (data : Chain entry.heap 1 xs)
    (next : r₀ 1=head xs) (clear : r₀ 5=.nil) :
    Dyed δ d entry after (u₀::xs) (⟨u₀.addr,i,point δ d u₀.point⟩::ys) := by
  have away : i∉xs.map Cell.addr := fun m => first.free (data.live _ m)
  have shell := (run.frame _ (Finmap.mem_of_lookup_eq_some first.shell) off).trans first.shell
  have value := (run.frame _ (Finmap.mem_of_lookup_eq_some first.base) away).trans first.base
  refine ⟨by rw [run.size,first.size,List.length_cons];omega,?_,?_,?_,?_,?_,first.more.trans run.more,?_,
    run.pivot_.trans first.pivot_,run.packet.trans first.packet⟩
  · refine ⟨_,shell,rfl,?_,⟨_,value,rfl,rfl⟩,run.chain⟩
    exact next.trans run.head_eq.symm
  · rw [List.map_cons,run.labels];rfl
  · rw [List.map_cons,run.shells];rfl
  · intro y m
    rcases List.mem_cons.mp m with rfl|m
    · exact first.free
    exact fun h => run.fresh y m (first.more h)
  · intro y m
    rcases List.mem_cons.mp m with rfl|m
    · change FingerTree.Code.read after.heap u₀.addr 5=_
      simp [FingerTree.Code.read,shell,setBase,clear]
    exact run.blank y m
  intro j live out
  rw [List.map_cons,List.mem_cons,not_or] at out
  exact (run.frame j (first.more live) out.2).trans (first.frame j live out.1)

end Dye

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
