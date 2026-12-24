module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorDyeWrite
import Mathlib.Tactic

/-! Compose coordinate evaluation and base allocation into one bounded step of the packet walk. -/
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

def body (δ : Tie.Dust) (d : Bool) : Routine 192 9 := .seq 0 ((compute δ d).code 0) push

structure Changed (entry after : Mem) (x : Cell) (r₀ : Fin 9 → Word)
    (q : Point) (cur : Word) (i : ℕ) : Prop where
  free : i∉entry.heap.keys
  size : after.size=entry.size+1
  shell : after.heap.lookup x.addr=some (setBase r₀ i)
  base : after.heap.lookup i=some (record q)
  more : entry.heap.keys⊆after.heap.keys
  frame : ∀j∈entry.heap.keys,j≠x.addr → after.heap.lookup j=entry.heap.lookup j
  pivot_ : after.reg 0=entry.reg 0
  packet : after.reg 1=entry.reg 1
  null : after.reg 2=entry.reg 2
  next : after.reg 4=cur

theorem step (δ : Tie.Dust) (d : Bool) (arg : entry.reg 4=.ptr u₀.addr)
    (lk : entry.heap.lookup u₀.addr=some r₀) (stored : r₀ 0=.ptr u₀.base)
    (data : Base entry.heap u₀) :
    ∃t i,(body δ d).Runs entry t 273 (entry.size+1) ∧
      Changed entry t u₀ r₀ (point δ d u₀.point) (r₀ 1) i := by
  obtain ⟨m,go,heap,x,y,addr,nxt,p₀,p₁,p₂⟩ := compute_exec δ d arg
    ⟨by simp [FingerTree.Code.read,lk,stored],data⟩
    (show FingerTree.Code.read entry.heap u₀.addr 1=some (r₀ 1) by simp [FingerTree.Code.read,lk])
  let i := BridgeCode.fresh m
  let q := point δ d u₀.point
  let t := painted m u₀.addr r₀ q
  have at_ : m.heap.lookup u₀.addr=some r₀ := heap ▸ lk
  have live := Finmap.mem_of_lookup_eq_some at_
  have free : i∉m.heap.keys := fresh_unused m
  have ne : i≠u₀.addr := fun eq => free (eq ▸ live)
  have sz : m.size=entry.size := congrArg (fun h : Storage => h.keys.card) heap
  have exec := Routine.seq_runs 0 ((compute δ d).sound 0 go).1 (push_runs (q:=q) addr at_ x y)
  have keys : t.heap.keys=insert i m.heap.keys := by
    change ((m.heap.insert i (record q)).insert u₀.addr (setBase r₀ i)).keys=_
    rw [insertKeys,insertKeys,Finset.insert_eq_of_mem (Finset.mem_insert_of_mem live)]
  have lim := compute_fee δ d
  refine ⟨t,i,exec.mono (by omega) (by rw [sz];omega),heap ▸ free,?_,Finmap.lookup_insert ..,
    (Finmap.lookup_insert_of_ne _ ne).trans (Finmap.lookup_insert ..),?_,?_,p₀,p₁,p₂,nxt⟩
  · change t.heap.keys.card=_
    rw [keys,Finset.card_insert_of_notMem free];exact congrArg Nat.succ sz
  · rw [keys,heap];exact Finset.subset_insert ..
  intro j old away
  have skip : j≠i := fun eq => free (heap ▸ eq ▸ old)
  rw [←heap]
  exact (Finmap.lookup_insert_of_ne _ away).trans (Finmap.lookup_insert_of_ne _ skip)

end Dye

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
