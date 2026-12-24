module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorDyeScan
import Mathlib.Tactic

/-! Stage a packet of coded cells using only the uncoded pointer chain from the caller. The original chain is borrowed. Every new base and every new shell has a fresh address. -/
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

def make (δ : Tie.Dust) (d : Bool) : Routine 192 9 := .seq 0 (clone.bank 182) (convert δ d)

structure Private (entry after : Mem) (ps : List Point) (ys : List Cell) : Prop where
  size : after.size=entry.size+2*ps.length
  chain : Chain after.heap 1 ys
  values : ys.map Cell.point=ps
  ext : Extends entry.heap after.heap
  shells : ∀i∈ys.map Cell.addr,i∉entry.heap.keys
  bases : ∀x∈ys,x.base∉entry.heap.keys
  blank : ∀x∈ys,FingerTree.Code.read after.heap x.addr 5=some .nil
  arg : after.reg 0=entry.reg 0
  packet : after.reg 1=head ys

theorem make_runs (δ : Tie.Dust) (d : Bool)
    (arg : Packet D entry.heap L (entry.reg 1)) :
    ∃t ys,(make δ d).Runs entry t (283*L.length+10) (entry.size+2*L.length) ∧
      Private entry t (L.map (point δ d)) ys := by
  obtain ⟨xs,hd,chain,pts,_⟩ := arg.contents
  let extra := entry.extra (R:=10) (K:=182)
  obtain ⟨b,zs,go,copy,addr,list,_⟩ :=
    clone_runs (entry.base (R:=10) (K:=182)) xs chain hd
  have first := clone.bank_runs extra go
  unfold extra at first
  rw [PointerMachine.Store.extend_base] at first
  let m : Mem := b.extend extra
  let u := (m.put 4 (m.reg 1)).put 2 .nil
  have begin_ : ready.exec m=some u := rfl
  obtain ⟨t,ys,next,run⟩ := scan_runs (entry:=u) δ d copy.chain copy.blank list rfl
  have rest := Routine.seq_runs 0 (ready.sound 0 begin_).1 next
  have all := Routine.seq_runs 0 first rest
  have len : xs.length=L.length := by rw [←pts,List.length_map]
  have n : zs.length=L.length := copy.count.trans len
  have size : u.size=entry.size+L.length := by rw [←len];exact copy.room
  have sz : m.size=u.size := rfl
  have fresh : ∀j∈zs.map Cell.addr,j∉entry.heap.keys :=
    fun _ mj => new_cells copy.fresh _ (List.mem_reverse.mpr mj)
  have fee : ready.cost=3 := rfl
  have small : (entry.base (R:=10) (K:=182)).size=entry.size := rfl
  refine ⟨t,ys,all.mono (by omega) (by omega),?_,run.chain,?_,?_,?_,?_,run.blank,
    run.pivot_.trans addr,run.packet.trans (list.trans run.head_eq.symm)⟩
  · rw [run.size,List.length_map];omega
  · rw [run.labels,copy.points,pts]
  · intro i row lk
    have live := Finmap.mem_of_lookup_eq_some lk
    have slot : u.heap.lookup i=some row := copy.extends_ _ _ lk
    exact (run.frame i (Finmap.mem_of_lookup_eq_some slot) (fun hit => fresh _ hit live)).trans slot
  · rw [run.shells];exact fresh
  intro x hx m
  exact run.fresh x hx (copy.extends_.keys m)

theorem Private.fields (e : Private entry after L xs)
    (base : SharedHandle.Creation.Ready a I dir l r A B es)
    (same : a.heap=entry.heap) (arg : entry.reg 0=.ptr (locate es p)) :
    PacketView a after I dir l r A B es p L xs (xs.map (fun x => (x.point,x.base))) := by
  refine ⟨base,e.values,rfl,e.chain,same ▸ e.ext,same ▸ e.shells,e.blank,?_,e.arg.trans arg,e.packet⟩
  intro x hx hit
  exact e.bases x hx (same ▸ Retained.root_live base hit)

end Dye

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
