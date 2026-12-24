module

public import DCH.Merger.Machine.ScanPivotNativeTurnCombine
import Mathlib.Tactic

/-! A side-changing family of deletion traces can be certified solely from the old public and source adjacencies. -/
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

namespace Zig.Turn
open March Memo Trim
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point}

namespace Full
open Glide

open History

def PriorShown (I : Inputs) (d : Bool) (p : Point) :=
  ∀U V,I.side d=U++p::V → ∀q∈U.getLast?,q∈I.visible

def Entrance (I : Inputs) (d : Bool) (p : Point) :=
  PriorShown I d p ∧ ∃left right,I.visible=left++p::right ∧
    (∀x∈left.getLast?,x∈I.side (!d)) ∧
    ((∃x,x∈left.getLast?) ∨ (∀y∈right.head?,y∈I.side d) ∨
      ∀U V,I.side d=U++p::V → ∀q∈V.head?,q∈I.visible)

theorem Entrance.localEdit (e : Entrance I d p) (ok : I.Legal) (legal : LegalReplace I d p []) :
    LocalEdit I d p [] := by
  obtain ⟨shown,left,right,cut,low,policy⟩ := e
  obtain ⟨U,V,piece⟩ := Tie.split ok legal (by simp)
  let J := I.replace d p []
  have next (q : Point) (n : q∈I.report J) (m : q∈J.side d) : q∈V.head? := by
    have hit := slab_visible ok legal piece n m
    rw [slab,List.append_nil] at hit
    exact Option.mem_toList.mp ((List.mem_append.mp hit).resolve_left (fun h =>
      of_decide_eq_true (List.mem_filter.mp n).2 (shown U V piece.old q (Option.mem_toList.mp h))))
  have only : Region.Single I d p [] := fun x a b y c d' =>
    Option.some.inj ((show V.head?=some x from next _ a b).symm.trans (next _ c d'))
  have clean (avoid : ∀x∈I.report J,x∉J.side d) : LocalEdit I d p [] := by
    refine Or.inl ⟨⟨left,right,cut,low⟩,by simp,?_⟩
    intro x hx
    rw [←Solo.other_after I d p []]
    exact (Swing.side_or (List.mem_filter.mp hx).1).resolve_left (avoid x hx)
  cases right with
  | nil =>
    have last := right_open ok piece cut
    exact clean (fun _ a m => by have h := next _ a m;simp [last] at h)
  | cons y right =>
    by_cases high : y∈I.side d
    · apply clean
      intro x hx mx
      have last := Swing.one_edited ok legal cut high piece hx mx
      exact of_decide_eq_true (List.mem_filter.mp hx).2 (shown _ _ piece.old _ last)
    have other := (Swing.side_or (show y∈I.visible by simp [cut])).resolve_left high
    rcases policy with ⟨b,at_⟩|same|ends
    · exact Or.inr ⟨left,right,b,y,cut,at_,low b at_,other,by simp,only⟩
    · exact False.elim (high (same _ rfl))
    · exact clean (fun x h m => of_decide_eq_true (List.mem_filter.mp h).2
        (ends U V piece.old x (next _ h m)))

def Entrances : Inputs → List Request → Prop
  | _,[] => True
  | I,e::es => e.packet=[] ∧ Entrance I e.side e.point ∧ Entrances (e.next I) es

variable {before after : History.State} {jobs : List Request} {time peak : ℕ}

theorem entrances (run : Executes D h dir l r before f jobs after F time peak j skipped)
    (pass : Entrances before.input jobs) : CrossingEdits before.input jobs := by
  induction run with
  | nil => trivial
  | cons head _ ih =>
    obtain ⟨empty,allowed,rest⟩ := pass
    obtain ⟨_,_,ready,_⟩ := head.old.ordinary.resident.1.expose
    have legal := head.eligible.edit
    rw [empty] at legal
    rw [←head.update] at rest
    have later := ih rest
    rw [head.update] at later
    exact ⟨by rw [empty];exact allowed.localEdit ready.legal legal,later⟩

theorem deletions (run : Executes D h dir l r before f jobs after F time peak j skipped)
    (pass : Entrances before.input jobs) : time≤3831*units before.input jobs :=
  crossing run (entrances run pass)

end Full

end Zig.Turn

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
