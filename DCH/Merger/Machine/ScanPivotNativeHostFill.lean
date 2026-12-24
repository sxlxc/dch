module

public import DCH.Merger.Machine.ScanPivotNativeHostExtend
import Mathlib.Tactic

/-! Creation uses the very same attachment loop twice. It starts from each side header and stops at the null link even if the source is empty. -/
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

def reset : Small := ops [.assignment (.clear 0),.assignment (.clear 7),.assignment (.clear 8)]

def fill (d : Bool) : Routine 10 9 := .seq 0 (reset.code 0) (attach d)

def layout (c : Specialized.Setting) (v₀ : Labelled.Manager c.inner) (I : Inputs) (d : Bool)
    (ρ : ℕ → ℕ) (h : Storage) (loc : Point → ℕ) : File :=
  ⟨shell h d loc,ρ ∘ peer c v₀ d,ρ ∘ source c v₀ d,loc,ρ ∘ address c v₀ I⟩

theorem fill_runs (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (dis : exclusive I) (initial : Stored D dir l r A B I loc s.heap)
    (plane : Image heap_ ρ s.heap dir l r A B loc)
    (bounds : Bounds s.heap dir (link_ before_) (link_ after_))
    (root : s.reg 9=.ptr dir) (d : Bool) :
    ∃t,(fill d).Runs s t (16*(I.side d).length+28) s.size ∧
      Tied s.heap t.heap (layout c v₀ I d ρ s.heap loc) (I.side d) ∧
      t.reg 9=.ptr dir ∧ Stored D dir l r A B I loc t.heap := by
  let a := ((s.put 0 .nil).put 7 .nil).put 8 .nil
  have go := (reset.sound 0 (s:=s) (t:=a) rfl).1
  have st := staged (s:=a) initial root
  obtain ⟨input,guard⟩ := prepared (d:=d) (left:=[]) (right:=[]) (arc:=I.side d)
    state fits dis plane.lay bounds st plane.apart rfl rfl (by simp [Back]) (by simp)
  obtain ⟨t,run,e,frame⟩ := attach_runs (s:=a) rfl input
  have cost : reset.cost≤7 := by decide
  exact ⟨t,(Routine.seq_runs 0 go run).mono (by omega) (by simp [show a.size=s.size from rfl]),e,
    (frame _ (by decide)).trans root,(e.retained guard).stored initial⟩

def populate : Routine 10 9 := .seq 0 (fill false) (fill true)

theorem populate_runs (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (dis : exclusive I) (initial : Stored D dir l r A B I loc s.heap)
    (plane : Image heap_ ρ s.heap dir l r A B loc)
    (bounds : Bounds s.heap dir (link_ before_) (link_ after_))
    (root : s.reg 9=.ptr dir) :
    ∃t,populate.Runs s t (16*(I.left.length+I.right.length)+57) s.size ∧
      t.heap.keys=s.heap.keys ∧ Housing c v₀ ρ D dir l r A B I loc t.heap ∧
      (∀i∈s.heap.keys,(∀d,∀q∈I.side d,i≠ρ (source c v₀ d q) ∧ i≠loc q) →
        t.heap.lookup i=s.heap.lookup i) := by
  obtain ⟨b,one,first,dir_,post⟩ := fill_runs state fits dis initial plane bounds root false
  have half := first_pass (d:=false) state fits dis (staged initial root) plane bounds rfl first
  have next : Image heap_ ρ b.heap dir l r A B loc :=
    ⟨half.lay,half.apart,fun _ m => first.keys ▸ plane.live _ m⟩
  obtain ⟨t,two,last,_,done_⟩ := fill_runs state fits dis post next half.bounds dir_ true
  have cache := closed (d:=true) state fits dis (staged post dir_) half (fun _ m => m) last
  have size : b.size=s.size := congrArg Finset.card first.keys
  have keys := last.keys.trans first.keys
  refine ⟨t,(Routine.seq_runs 0 one two).mono ?_ (by simp [size]),keys,
    ⟨done_,cache,fun _ m => keys ▸ plane.live _ m⟩,?_⟩
  · simp [Inputs.side];omega
  intro i live off
  have clear (d : Bool) :
      i∉(I.side d).map (ρ ∘ source c v₀ d) ∧ i∉(I.side d).map loc := by
    constructor <;> intro hit <;> obtain ⟨q,m,e⟩ := List.mem_map.mp hit
    · exact (off _ _ m).1 e.symm
    exact (off _ _ m).2 e.symm
  exact (last.off (first.keys ▸ live) (clear true).1 (clear true).2).trans
    (first.off live (clear false).1 (clear false).2)

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
