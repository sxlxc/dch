module
public import DCH.Unified.Merger.SpineCore.Trace
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Seek
open Overlay Historical Set GuardIndex Init
open Cross (Stu Model)
open DisjointCoreFront (Across)
variable {τ : Params} {A I : Inputs} {x : Data} {b d mid rev halt : Bool}
  {c : Columns} {z : SiteData} {query : Point} {l r : List SiteData} {w : Word} {n : ℕ}

variable {seg : List SiteData} {a : Word}

theorem Trace.weaken (path : Trace x τ A b mid d query n a w) {k : ℕ} (le : n ≤ k) :
    Trace x τ A b mid d query k a w := by
  induction path generalizing k with
  | done cut test =>
    cases k with
    | zero => omega
    | succ => exact .done cut test
  | step cut test _ ih =>
    cases k with
    | zero => omega
    | succ => exact .step cut test (ih (by omega))

def Skip (τ : Params) (A : Inputs) (b d : Bool) (query : Point) (z : SiteData) :=
  ∃ rev, Test τ A b false d query z false rev

theorem west (cut : spine x = l ++ (seg ++ r))
    (skip : ∀ z ∈ seg, Skip τ A b false query z)
    (stop : Trace x τ A b false false query n (backPtr l) w) :
    Trace x τ A b false false query (n + seg.length) (backPtr (l ++ seg)) w := by
  induction seg using List.reverseRecOn generalizing r with
  | nil => simpa using stop
  | append_singleton zs z ih =>
    have chain : spine x = (l ++ zs) ++ z::r := by simpa using cut
    obtain ⟨rev,test⟩ := skip z (by simp)
    have next := ih (r:=z::r) (by simpa using chain)
      (fun _ m => skip _ (List.mem_append_left _ m))
    rw [List.length_append,List.length_singleton,←Nat.add_assoc]
    rw [show backPtr (l ++ (zs ++ [z])) = .ptr z.addr by simp [backPtr,←List.append_assoc,optPtr]]
    exact .step chain test next

theorem east (cut : spine x = l ++ (seg ++ r))
    (skip : ∀ z ∈ seg, Skip τ A b true query z)
    (stop : Trace x τ A b false true query n (head r) w) :
    Trace x τ A b false true query (n + seg.length) (head (seg ++ r)) w := by
  induction seg generalizing l with
  | nil => simpa using stop
  | cons z zs ih =>
    obtain ⟨rev,test⟩ := skip z List.mem_cons_self
    have next := ih (l:=l++[z]) (by simpa using cut) (fun _ m => skip _ (.tail _ m))
    rw [List.length_cons,←Nat.add_assoc]
    exact .step (z:=z) (r:=zs++r) cut test next

theorem back_single {ys : List SiteData} : backPtr (ys++[z]) = .ptr z.addr := by
  simp [backPtr,optPtr]

end Seek

end DCH.Unified.Merger.SpineCore
