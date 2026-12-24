module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorDyeRows
public import DCH.Machine.Until
import Mathlib.Tactic

/-! A full encoding pass allocates one base per copied shell with a checked linear bound for every finite scale. -/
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

def scan (δ : Tie.Dust) (d : Bool) : Routine 192 9 := .repeatUntil (.equal 4 2) 0 (body δ d)

theorem scan_runs (δ : Tie.Dust) (d : Bool)
    (chain : Chain entry.heap 1 xs)
    (clean : ∀x∈xs,FingerTree.Code.read entry.heap x.addr 5=some .nil)
    (arg : entry.reg 4=head xs) (nil_ : entry.reg 2=.nil) :
    ∃t ys,(scan δ d).Runs entry t (275*xs.length+1) (entry.size+xs.length) ∧
      Dyed δ d entry t xs ys := by
  induction xs generalizing entry with
  | nil =>
    have done_ : (Comparison.equal 4 2).target entry=some true := by
      simp [Comparison.target,arg,nil_,head]
    refine ⟨entry,[],?_,rfl,trivial,rfl,rfl,by simp,by simp,Finset.Subset.refl _,fun _ _ _ => rfl,rfl,rfl⟩
    simpa [scan] using Routine.until_done (body:=body δ d) (reg:=0) done_
  | cons x xs ih =>
    have off := (List.nodup_cons.mp chain.nodup).1
    have pay := Chain.hasPayload chain List.mem_cons_self
    obtain ⟨r,lk,stored,nxt,base,tail⟩ := chain
    have active_ : (Comparison.equal 4 2).target entry=some false := by
      simp [Comparison.target,arg,nil_,head]
    obtain ⟨m,i,go,st⟩ := step δ d arg lk stored base
    have fresh : ∀y∈xs,FingerTree.Code.read m.heap y.addr 5=some .nil := by
      intro y hy
      have mem := List.mem_map_of_mem (f:=Cell.addr) hy
      have keep := st.frame _ (tail.live _ mem) (fun eq => off (eq ▸ mem))
      rw [FingerTree.Code.read,keep]
      exact clean y (.tail _ hy)
    obtain ⟨t,ys,run,valid⟩ := ih (entry:=m) (tail_copy pay tail off st.frame)
      fresh (st.next.trans nxt) (st.null.trans nil_)
    have blank : r 5=.nil := by simpa [FingerTree.Code.read,lk] using clean x List.mem_cons_self
    have all := cons st valid off tail nxt blank
    have loop := Routine.until_step (test:=.equal 4 2) (reg:=0) active_ go run
    exact ⟨t,_,loop.mono (by rw [List.length_cons];omega)
      (by rw [st.size,List.length_cons];omega),all⟩

def ready : Code := .seq (assign (.copy 1 4)) (assign (.clear 2))

def convert (δ : Tie.Dust) (d : Bool) : Routine 192 9 := .seq 0 (ready.code 0) (scan δ d)

end Dye

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
