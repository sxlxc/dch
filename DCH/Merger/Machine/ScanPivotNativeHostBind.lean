module

public import DCH.Merger.Machine.ScanPivotNativeHostPartial
import Mathlib.Tactic

/-! Reading the saved predecessor after a splice is sufficient to fill all missing associations, with a constant number of register operations per inserted row. -/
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

theorem bind (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (dis : exclusive I) (stage : Staged w I dir l r A B loc seen)
    (partial_ : Partial c v₀ ρ w.heap I dir l r A B loc arc)
    (shape : cells d A B=pre++xs++post) (points : xs.map Cell.point=arc)
    (prior : w.regs 7=ptr (lastAddr pre)) (after : w.regs 8=ptr (headAddr post))
    (zero : w.regs 0=.nil) :
    ∃t,(attach d).Runs ⟨w.regs,w.heap⟩ t (16*arc.length+20) w.heap.keys.card ∧
      Tied w.heap t.heap file_ arc ∧ fixed ⟨w.regs,w.heap⟩ t ∧ Protected file_ arc dir l r A B loc ∧
      Cache c v₀ ρ t.heap I dir l r A B loc := by
  have source_ : (cells d A B).map Cell.point=I.side d := by
    cases d <;> first | exact stage.left | exact stage.right
  have cut : I.side d=pre.map Cell.point++arc++post.map Cell.point := by
    rw [←source_,shape,List.map_append,List.map_append,points]
  have active := (compact stage d).2.1.of_map _
  rw [cut] at active
  have left : Back w.heap link_ loc (pre.map Cell.point) := by
    intro q m
    have hit : q∈I.side d := cut ▸ List.mem_append_left _ (List.mem_append_left _ m)
    exact partial_.back _ (Tie.side_in hit) ((List.nodup_append'.mp
      (List.nodup_append.mp active).1).2.2 m)
  obtain ⟨reg,stop⟩ := prev_next stage shape prior after
  obtain ⟨input,guard⟩ := prepared state fits dis partial_.lay partial_.bounds stage partial_.apart reg stop left cut
  obtain ⟨t,run,tied,keep⟩ := attach_runs zero input
  exact ⟨t,run,tied,keep,guard,closed state fits dis stage partial_
    (fun _ m => cut ▸ List.mem_append_left _ (List.mem_append_right _ m)) tied⟩

theorem post_snap (e : Tied w.heap t.heap f L) (guard : Protected f L dir l r A B loc)
    (fixed : fixed ⟨w.regs,w.heap⟩ t)
    (snap : Snapshot D h w dir l r A B I d p L left right loc) :
    Snapshot D h ⟨t.reg,t.heap⟩ dir l r A B I d p L left right loc := by
  have stage := SourceFrame.staged snap.staged (e.source guard)
  have stage' : Staged ⟨t.reg,t.heap⟩ target_ dir l r A B loc I.visible := by
    obtain ⟨ok,root,e,f,g,u,v,i,j,k,l,m⟩ := stage
    refine ⟨ok,?_,e,f,g,u,v,i,j,k,l,m⟩
    exact ⟨(fixed _ (by decide)).trans root.current,root.2,root.3,root.4,root.5⟩
  refine ⟨stage',snap.bases,snap.old,snap.now,snap.guards,snap.incoming,
    (fixed _ (by decide)).trans snap.nil_,(fixed _ (by decide)).trans snap.lo,
    (fixed _ (by decide)).trans snap.hi,?_,?_⟩
  · intro q hit vis j hj
    exact (e.frame _ _ (.inl (by rcases hj with rfl|rfl|rfl <;> decide))
      (.inl (by rcases hj with rfl|rfl|rfl <;> decide))).trans (snap.keep _ hit vis _ hj)
  intro q hit no
  exact (e.frame _ _ (.inl (by decide)) (.inl (by decide))).trans (snap.blank _ hit no)

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
