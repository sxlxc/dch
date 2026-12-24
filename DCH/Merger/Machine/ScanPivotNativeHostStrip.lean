module

public import DCH.Merger.Machine.ScanPivotNativeHostTrack
import Mathlib.Tactic

/-! A finite merger state determines the ordered new interval directly through the old guards, without enumerating a report to construct an auxiliary input. -/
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

def low (name : Point → ℕ) (left : List Point) (head_ : ℕ) :=
  (left.getLast?.map name).getD head_

def high (name : Point → ℕ) (right : List Point) (stop : ℕ) :=
  (right.head?.map name).getD stop

theorem Track.interval
    (full : Track h (head_::J.visible.map key) stop)
    (cut : J.visible=left++arc++right) :
    Track h (low key left head_::arc.map key) (high key right stop) := by
  obtain ⟨pre,first⟩ : ∃pre,head_::left.map key=pre++[low key left head_] := by
    cases left using List.reverseRecOn with
    | nil => exact ⟨[],rfl⟩
    | append_singleton left q => exact ⟨head_::left.map key,by simp [low]⟩
  obtain ⟨post,last⟩ : ∃post,right.map key++[stop]=high key right stop::post := by
    cases right with
    | nil => exact ⟨[],rfl⟩
    | cons q qs => exact ⟨qs.map key++[stop],rfl⟩
  have all_ := full.nd
  rw [cut,List.map_append,List.map_append] at all_
  have join : (head_::(left.map key++arc.map key++right.map key))++[stop] =
      pre++(low key left head_::arc.map key)++high key right stop::post := by
    rw [←last]
    simpa only [List.append_assoc,List.cons_append,List.singleton_append,List.nil_append] using
      congrArg (·++(arc.map key++right.map key++[stop])) first
  rw [join] at all_
  have forward := full.rows
  rw [cut,List.map_append,List.map_append] at forward
  have combined : head_::(left.map key++arc.map key++right.map key)=
      (pre++(low key left head_::arc.map key))++right.map key := by
    simpa only [List.append_assoc,List.cons_append,List.singleton_append,List.nil_append] using
      congrArg (·++(arc.map key++right.map key)) first
  rw [combined] at forward
  have segment := ((links_append ..).mp ((links_append ..).mp forward).1).2
  have node : nextAt (right.map key) (.ptr stop)=.ptr (high key right stop) := by cases right <;> rfl
  rw [node] at segment
  rw [List.append_assoc] at all_
  have nd := (List.nodup_append.mp all_).2.1
  have eq : high key right stop::post=[high key right stop]++post := rfl
  rw [eq,←List.append_assoc] at nd
  exact ⟨segment,(List.nodup_append.mp nd).1⟩

theorem track_stream (path : Track h (head_::arc.map key) stop)
    (pair_ : ∀q∈arc,Pair h (key q) (loc q)) :
    FingerTree.Code.read h head_ 6=some (nextAt (arc.map key) (.ptr stop)) ∧
    Stream h key loc stop arc := by
  refine ⟨path.rows.1,?_⟩
  have tail : Track h (arc.map key) stop := ⟨path.rows.2,(List.nodup_cons.mp path.nd).2⟩
  clear path
  induction arc with
  | nil => trivial
  | cons q qs ih =>
    have nd := List.nodup_cons.mp tail.nd
    exact ⟨fun e => nd.1 (List.mem_append_right _ (List.mem_singleton.mpr e)),
      pair_ _ List.mem_cons_self,tail.rows.1,ih (fun x m => pair_ _ (.tail _ m)) ⟨tail.rows.2,nd.2⟩⟩

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
