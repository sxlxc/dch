module

public import DCH.Merger.Machine.ScanPivotNativeHostReturn
import Mathlib.Tactic

/-! A fixed finite routine now executes the entire compact update including attachment, every bridge, and publication. Its only external phase is updating the finite coded certificate on the disjoint rows. -/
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

def edit (d : Bool) : Routine 10 9 := .seq 0 (Borrowed.program d) (program d)

structure Result (c : Specialized.Setting) (v₁ : Labelled.Manager c.inner) (ρ : ℕ → ℕ)
    (D : Physical.Directory) (s t : Local) (dir l r : ℕ) (A B : List Cell)
    (es : List Item) (I J : Inputs) (d : Bool) (L : List Point)
    (start loc : Point → ℕ) : Prop where
  size : t.size+2=s.size+2*L.length+(I.report J).length
  stable : ∀q∈I.points,loc q=start q
  valid : (publicTable loc t.heap).Valid J
  output : ((I.report J).map loc).map (peek t.heap)=(I.report J).map some
  resident : ∃A' B',Housing c v₁ ρ D dir l r A' B' J loc t.heap ∧
    Transfer D t.heap (I.report J) (t.reg 0) (publicTable loc t.heap)
      (Housing c v₁ ρ D dir l r A' B' J loc) ∧
    PrivateChange s.heap A B A' B' I J start loc
  frame : ∀i∈s.heap.keys,i∉owned dir l r A B es →
    i∉L.map (ρ ∘ source c v₁ d) → t.heap.lookup i=s.heap.lookup i
  fresh : OutputOwned s t dir l r A B es

theorem edit_runs (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (fit : (target_).points⊆c.domain) (dis : exclusive I) (now : exclusive target_)
    (legal : LegalReplace I d p L) (gone : p∉L)
    (run : (Specialized.ops c).replace v₀ d (name p) L out)
    (ready : SharedHandle.Creation.Ready a I dir l r A B es) (same : s.heap=a.heap)
    (align_ : ∀q∈(A++B).map Cell.point,locate es q=start q)
    (initial : Stored D dir l r A B I start s.heap)
    (mounted_ : Mount c v₀ out.state ρ s.heap I p dir l r A B es start)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (ne : dir≠headers l r d)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) :
    ∃t loc,(edit d).Runs s t (53*L.length+86*(fresh_).length+204)
      (s.size+2*L.length+(fresh_).length) ∧
      Tagged c out.state target_ freshName_ ∧
      Result c out.state ρ D s t dir l r A B es I target_ d L start loc := by
  have away : p∉I.side (!d) := fun m => by
    have bad := Bordered.owner dis legal.present m
    cases d <;> contradiction
  have missing := absent ready legal gone away
  have arg_ : s.reg 0=.ptr (locate es p) := by
    rw [align_ _ (points_of_ready ready (Tie.visible_point legal.exposed))];exact arg
  rw [same] at mounted_
  obtain ⟨w,pre,old,post,xs,loc,first,size,guards,up⟩ :=
    call_dir ready same arg_ root packet legal gone away now initial.1.bases private_ ne mounted_.bounds
  obtain ⟨left,right,cut⟩ := List.append_of_mem legal.exposed
  obtain ⟨snap,stable⟩ :=
    snapshot ready align_ (same ▸ initial.1) (same ▸ initial.2) legal gone away up cut
  obtain ⟨tags,partial_⟩ := mounted state fits fit dis now legal gone missing run ready align_
    mounted_ guards up
  obtain ⟨t,last,post_⟩ := program_runs snap legal missing now tags fit partial_
    (pre:=pre) (post:=post) (xs:=xs) (by cases d <;> rfl) up.inserts up.before up.after_
  have live (i) (hi : i∈a.heap.keys) (off : i∉owned dir l r A B es) : i∈w.heap.keys := by
    rw [Finmap.mem_keys,←Finmap.lookup_isSome,up.frame _ hi off]
    exact Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp hi)
  obtain ⟨housed,sent⟩ := post_.after tags fit up.historical
    (fun _ m => live _ (mounted_.rows.live _ m).1 (mounted_.rows.live _ m).2)
    (fun _ m => Tie.inserted ready.legal legal gone m)
  rw [←same] at size
  change w.heap.keys.card+2=s.size+2*L.length at size
  refine ⟨t,loc,(Routine.seq_runs 0 first last).mono (by omega) (by omega),tags,
    ⟨?_,stable,post_.valid,post_.output,
      ⟨_,_,housed,sent,same ▸ private_change up stable⟩,?_,?_⟩⟩
  · rw [post_.size];omega
  · intro i hi off q
    rw [same] at hi ⊢
    exact outside (out:=out) ready up post_ hi off q
  intro cells ref chain i hi
  exact or_iff_not_imp_right.mpr (fun off old_ =>
    post_.reserved cells ref chain i hi (live _ (same ▸ old_) off))

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
