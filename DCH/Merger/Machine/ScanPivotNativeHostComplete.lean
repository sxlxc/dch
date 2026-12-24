module

public import DCH.Merger.Machine.ScanPivotNativeHostOpen
import Mathlib.Tactic

/-! One fixed finite program dispatches, repairs and publishes directly from the finite representative's resident thread. It has no report argument, oracle, or precomputed work list. -/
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

def complete : Routine 10 9 := .seq 0 (enter.code 0) publish

theorem complete_runs (snap : Snapshot D h w dir l r A B I d p L left right loc)
    (legal : LegalReplace I d p L) (missing : p∉(target_).points) (dis : exclusive target_)
    (state : Tagged c v₀ target_ name) (fit : (target_).points⊆c.domain)
    (lay : Plane heap_ ρ w.heap)
    (forward : Forward c v₀ ρ w.heap target_ loc)
    (bounds : Bounds w.heap dir (ρ (address c v₀ target_ before_)) (ρ (address c v₀ target_ after_)))
    (retains : Retains w.heap I target_ (ρ ∘ address c v₀ target_) loc) :
    ∃t,complete.Runs ⟨w.regs,w.heap⟩ t (86*(fresh_).length+106)
      (w.heap.keys.card+(fresh_).length) ∧
      Compact.Done D dir l r A B I target_ loc w t ∧
      Back t.heap (ρ ∘ address c v₀ target_) loc (target_).visible ∧
      ∀xs : List Cell,t.reg 0=head xs → Chain t.heap 1 xs → ∀i∈xs.map Cell.addr,i∉w.heap.keys := by
  let key := ρ ∘ address c v₀ target_
  have path := (tagged_track state fit legal.result lay).interval snap.now
  obtain ⟨first,stream⟩ := track_stream path (fun q hq =>
    pair state fit legal.result dis lay forward (List.mem_filter.mp hq).1)
  have item : Back w.heap key loc (left++right) := by
    intro q hq
    apply retains q <;> first | (rw [snap.old];simp at hq ⊢;tauto) | (rw [snap.now];simp at hq ⊢;tauto)
  let s : Local := ⟨w.regs,w.heap⟩
  obtain ⟨a,pre,heap,end_,slot,reg⟩ :=
    enter_exec (s:=s) snap.nil_ snap.staged.roots.current snap.lo snap.hi bounds item first
  change a.heap=w.heap at heap
  have start := (enter.sound 0 pre).1
  rw [show a=⟨a.reg,w.heap⟩ by cases a;subst_vars;rfl] at start
  let b : Memory := ⟨a.reg,w.heap⟩
  have staged : Staged b target_ dir l r A B loc I.visible := by
    obtain ⟨ok,root,e,f,g,u,v,i,j,k,l,m⟩ := snap.staged
    refine ⟨ok,?_,e,f,g,u,v,i,j,k,l,m⟩
    exact ⟨(reg _ (by decide)).trans root.current,root.2,root.3,root.4,root.5⟩
  have snap' : Snapshot D h b dir l r A B I d p L left right loc :=
    ⟨staged,snap.bases,snap.old,snap.now,snap.guards,snap.incoming,
      (reg _ (by decide)).trans snap.nil_,(reg _ (by decide)).trans snap.lo,
      (reg _ (by decide)).trans snap.hi,snap.keep,snap.blank⟩
  obtain ⟨t,body,done_,back,res⟩ := publish_runs snap' legal missing dis end_ slot stream retains
  have bill : enter.cost≤12 := by decide
  refine ⟨t,(Routine.seq_runs 0 start body).mono (by omega) ?_,
    ⟨done_.size,done_.next,done_.valid,done_.output,done_.packet,done_.frame⟩,back,res⟩
  change max s.size (s.size+_)≤s.size+_
  omega

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
