module

public import DCH.Merger.Machine.ScanPivotNativePhaseHistory
import Mathlib.Tactic

/-! A report test uses only the two source colors along the replacement interval and the pre-call neighboring guards. -/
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

namespace Zig.Phase
open March Memo Trim Region Glide Turn
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

def Contour (I : Inputs) (d : Bool) (p : Point) (L : List Point) :=
  p∉L ∧ ∃left right b y,I.visible=left++p::y::right ∧ left.getLast?=some b ∧ b∈I.side (!d) ∧
    Block (I.replace d p L) d (I.report (I.replace d p L)++[y]) ∧
    (y∈I.side d → L=[] ∨ Single I d p L)

theorem inside_allowed (cut : I.visible=left++p::y::right) (low : left.getLast?=some b)
    (mixed : b∈I.side (!d)) (high : y∈I.side d)
    (now : (target_).visible=left++fresh_++y::right)
    (gone : p∉L) (one : Single I d p L) : Allowed I d p L := by
  refine ⟨left,right,y,⟨cut,high,by simpa [low] using mixed⟩,
    Or.inr ⟨gone,one,high,left,right,cut,Or.inr (Or.inl ?_)⟩⟩
  have other : b∈(target_).side (!d) := by rw [Solo.other_after];exact mixed
  generalize eq : fresh_=R at now
  cases R using List.reverseRecOn with
  | nil =>
    rw [List.append_nil] at now
    exact Or.inl (no_report now)
  | append_singleton P q =>
    have edge : Adjacent (upperVertices (target_).points) q y := (prev_iff now).mp (by simp)
    rcases Swing.side_or (d:=d) (mem_upperChain.mpr edge.1) with same|opp
    · refine Or.inr (Or.inr ⟨⟨b,low,other⟩,q,same,edge,?_⟩)
      have prior : (target_).visible=(left++P)++q::y::right := by simpa using now
      cases P using List.reverseRecOn with
      | nil => exact ⟨b,other,(prev_iff prior).mp (by simpa using low)⟩
      | append_singleton R x =>
        have adj : Adjacent (upperVertices (target_).points) x q := (prev_iff prior).mp (by simp)
        rcases Swing.side_or (d:=d) (mem_upperChain.mpr adj.1) with mine|opp
        · have id := one x (by simp [eq]) mine q (by simp [eq]) same
          exact False.elim (adj.2.2.1.ne (congrArg Prod.fst id))
        · exact ⟨x,opp,adj⟩
    · exact Or.inr (Or.inl ⟨q,opp,edge⟩)

theorem Contour.starts (shape : Contour I d p L)
    (ready : Ready a I dir l r A B es) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) : Starts I d p L := by
  obtain ⟨gone,left,right,b,y,cut,low,mixed,block,single⟩ := shape
  have high := (advance_guard cut (show y∈(y::right).head? from rfl)).1
  rcases Swing.side_or (d:=d) high with own|other
  · have now : (target_).visible=left++fresh_++y::right :=
      JoinDelete.chain_splice (absent ready legal gone away) legal.union_shrinks
        (fun _ m ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp m)) ne) cut
    have next : y∈(target_).side d := keep_side own (fun eq =>
      (advance_guard cut (show y∈(y::right).head? from rfl)).2.ne' (congrArg Prod.fst eq))
    refine Or.inl ⟨?_,fun a h o u m lt => block y (by simp) next a
      (List.mem_append_left _ h) o (below now h) u (List.mem_append_left _ m) lt⟩
    rcases single own with empty|one
    · exact ⟨left,right,y,⟨cut,own,by simpa [low] using mixed⟩,Or.inl empty⟩
    · exact inside_allowed cut low mixed own now gone one
  · refine Or.inr (Or.inr ⟨left,right,b,y,cut,low,mixed,other,gone,?_⟩)
    intro x hx a q hq b lt z hz lo
    exact block x (List.mem_append_left _ hx) a q (List.mem_append_left _ hq) b lt z
      (List.mem_append_left _ hz) lo

open History
variable {before after : History.State} {jobs : List Request} {time peak : ℕ}

def Contours (d : Bool) : Inputs → List Request → Prop
  | _,[] => True
  | I,e::es => e.side=d ∧ Contour I d e.point e.packet ∧ Contours d (e.next I) es

theorem contours (run : Full.Executes D h dir l r before f jobs after F time peak j skipped)
    (h : Contours d before.input jobs) : HistoryOn d before.input jobs := by
  induction run with
  | nil => trivial
  | cons head _ ih =>
    obtain ⟨rfl,shape,rest⟩ := h
    obtain ⟨_,_,ready,_⟩ := head.old.ordinary.resident.1.expose
    rw [←head.update] at rest
    have later := ih rest
    rw [head.update] at later
    exact ⟨rfl,shape.starts ready head.eligible.edit head.eligible.away,later⟩

end Zig.Phase

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
