module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorFrame
import Mathlib.Tactic

/-! Install the association links in both directions without losing a single field required by the raw Remove routine. -/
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
theorem populate_runs (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (dis : exclusive I) (initial : Stored D dir l r A B I loc s.heap)
    (plane : Image heap_ φ s.heap dir l r A B loc)
    (bounds : Bounds s.heap dir (φ (ref_ before_)) (φ (ref_ after_)))
    (v : View heap_ φ s.heap) (root : s.reg 9=.ptr dir) :
    ∃t,populate.Runs s t (16*(I.left.length+I.right.length)+57) s.size ∧
      t.heap.keys=s.heap.keys ∧ View heap_ φ t.heap ∧ Housing c v₀ φ D dir l r A B I loc t.heap ∧
      (∀i∈s.heap.keys,(∀d,∀q∈I.side d,i≠φ (source c v₀ d q) ∧ i≠loc q) →
        t.heap.lookup i=s.heap.lookup i) := by
  obtain ⟨b,one,first,dir_,post⟩ := fill_runs state fits dis initial plane bounds root false
  have half := first_pass (d:=false) state fits dis (staged initial root) plane bounds rfl first
  have next : Image heap_ φ b.heap dir l r A B loc :=
    ⟨half.lay,half.apart,fun _ m => first.keys ▸ plane.live _ m⟩
  obtain ⟨t,two,last,_,done_⟩ := fill_runs state fits dis post next half.bounds dir_ true
  have cache := closed (d:=true) state fits dis (staged post dir_) half (fun _ m => m) last
  have size : b.size=s.size := congrArg Finset.card first.keys
  have keys := last.keys.trans first.keys
  have prior := View.fill (d:=false) state fits dis (staged initial root) plane.lay plane.apart v (fun _ m => m) first
  have final_ := View.fill (d:=true) state fits dis (staged post dir_) half.lay half.apart prior (fun _ m => m) last
  refine ⟨t,(Routine.seq_runs 0 one two).mono ?_ (by simp [size]),keys,final_,
    ⟨done_,cache,fun _ m => keys ▸ plane.live _ m⟩,?_⟩
  · simp [Inputs.side];omega
  intro i live off
  have clear (d : Bool) :
      i∉(I.side d).map (φ ∘ source c v₀ d) ∧ i∉(I.side d).map loc := by
    constructor <;> intro hit <;> obtain ⟨q,m,e⟩ := List.mem_map.mp hit
    · exact (off _ _ m).1 e.symm
    exact (off _ _ m).2 e.symm
  exact (last.off (first.keys ▸ live) (clear true).1 (clear true).2).trans
    (first.off live (clear false).1 (clear false).2)

theorem launch_runs (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (dis : exclusive I) (initial : Stored D dir l r A B I loc s.heap)
    (plane : Image heap_ φ s.heap dir l r A B loc)
    (back : ∀i j,FingerTree.Code.read heap_ i 8=some (.ptr j) →
      FingerTree.Code.read s.heap (φ i) 8=some (.ptr (φ j)))
    (v : View heap_ φ s.heap) (root : s.reg 9=.ptr dir)
    (coded : s.reg 6=.ptr (φ v₀.core.raw.store.source.root))
    (ne : ∀d,headers l r d≠dir) :
    ∃t,launch.Runs s t (16*(I.left.length+I.right.length)+90) s.size ∧
      t.heap.keys=s.heap.keys ∧ View heap_ φ t.heap ∧ Housing c v₀ φ D dir l r A B I loc t.heap ∧
      (∀i∈s.heap.keys,i≠dir → (∀d,∀q∈I.side d,i≠φ (source c v₀ d q) ∧ i≠loc q) →
        t.heap.lookup i=s.heap.lookup i) := by
  have anchors := guards state fits dis plane.lay back
  have live := Retained.read_live (initial.1.index.choose_spec.directory.header false)
  let m := s.put 6 (.ptr (φ v₀.core.raw.store.source.l))
  have first : (load 6 3 6).exec s=some m := by
    obtain ⟨_,_,st,_⟩ := state
    obtain ⟨_,ready⟩ := (show v₀.core.raw.store.model.Valid from st.ready.2.1).bridge.ready
    exact load_exec coded (plane.lay.more _ _ _ (.inr (.inl rfl)) ready.roots.leftHeader)
  obtain ⟨u,body,dir_,writes⟩ := install_exec (s:=m) anchors rfl root live
  let prefix_ : Small := .seq (load 6 3 6) install
  have step : prefix_.exec s=some u := by simp only [prefix_,Script.exec,first,Option.bind_some,body]
  obtain ⟨t,next,keys,resident,housed,frame⟩ :=
    populate_runs state fits dis (writes.stored ne initial) (writes.moved plane) writes.bounds (v.install (s:=s) plane writes) dir_
  have cost : prefix_.cost≤32 := by decide
  have size : u.size=s.size := congrArg Finset.card writes.keys
  refine ⟨t,(Routine.seq_runs 0 (prefix_.sound 0 step).1 next).mono (by omega) (by simp [size]),
    keys.trans writes.keys,resident,housed,?_⟩
  intro i hi outside clear
  exact (frame _ (show i∈u.heap.keys by rw [writes.keys];exact hi) clear).trans (writes.outside _ outside)

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
