module

public import DCH.Merger.Machine.ScanPivotNativeHostInstalled
import Mathlib.Tactic

/-! Starting with the two real roots on a shared heap, one finite installation routine establishes both directions of the projection in linear time with no additional rows. -/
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

def launch : Routine 10 9 :=
  .seq 0 ((Script.seq (load 6 3 6) install).code 0) populate

theorem launch_runs (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (dis : exclusive I) (initial : Stored D dir l r A B I loc s.heap)
    (plane : Image heap_ ρ s.heap dir l r A B loc)
    (back : ∀i j,FingerTree.Code.read heap_ i 8=some (.ptr j) →
      FingerTree.Code.read s.heap (ρ i) 8=some (.ptr (ρ j)))
    (root : s.reg 9=.ptr dir)
    (coded : s.reg 6=.ptr (ρ v₀.core.raw.store.source.root))
    (ne : ∀d,headers l r d≠dir) :
    ∃t,launch.Runs s t (16*(I.left.length+I.right.length)+90) s.size ∧
      t.heap.keys=s.heap.keys ∧ Housing c v₀ ρ D dir l r A B I loc t.heap ∧
      (∀i∈s.heap.keys,i≠dir → (∀d,∀q∈I.side d,i≠ρ (source c v₀ d q) ∧ i≠loc q) →
        t.heap.lookup i=s.heap.lookup i) := by
  have anchors := guards state fits dis plane.lay back
  have live := Retained.read_live (initial.1.index.choose_spec.directory.header false)
  let m := s.put 6 (.ptr (ρ v₀.core.raw.store.source.l))
  have first : (load 6 3 6).exec s=some m := by
    obtain ⟨_,_,st,_⟩ := state
    obtain ⟨_,ready⟩ := (show v₀.core.raw.store.model.Valid from st.ready.2.1).bridge.ready
    exact load_exec coded (plane.lay.more _ _ _ (.inr (.inl rfl)) ready.roots.leftHeader)
  obtain ⟨u,body,dir_,writes⟩ := install_exec (s:=m) anchors rfl root live
  let prefix_ : Small := .seq (load 6 3 6) install
  have step : prefix_.exec s=some u := by simp only [prefix_,Script.exec,first,Option.bind_some,body]
  obtain ⟨t,next,keys,housed,frame⟩ :=
    populate_runs state fits dis (writes.stored ne initial) (writes.moved plane) writes.bounds dir_
  have cost : prefix_.cost≤32 := by decide
  have size : u.size=s.size := congrArg Finset.card writes.keys
  refine ⟨t,(Routine.seq_runs 0 (prefix_.sound 0 step).1 next).mono (by omega) (by simp [size]),
    keys.trans writes.keys,housed,?_⟩
  intro i hi outside clear
  exact (frame _ (show i∈u.heap.keys by rw [writes.keys];exact hi) clear).trans (writes.outside _ outside)

theorem start_charge (creation : (Specialized.ops c).create I.left I.right out)
    (fits : I.points⊆c.domain) (ok : I.Legal) (K : ℕ) :
    K*out.time+(16*(I.left.length+I.right.length)+90)+K*out.state.phi≤
      charge K*(1+I.left.length+I.right.length) := by
  have cost := Nat.mul_le_mul_left K (Specialized.create_correct fits ok creation).cost
  rw [Nat.mul_add,←Nat.mul_assoc] at cost
  rw [charge,Nat.add_mul]
  omega

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
