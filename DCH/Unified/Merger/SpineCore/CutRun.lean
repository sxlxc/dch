module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.SpineCore.Thread
public import DCH.Unified.Merger.DisjointCoreWindow.Wing
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Ends
open DisjointCoreCreate.Bridge DisjointCoreFront

def enter (i : ℕ) (a b : Loc) := a.shortcut ≠ b.shortcut ∧ b.shortcut = some i
def leave (i : ℕ) (a b : Loc) := a.shortcut ≠ b.shortcut ∧ a.shortcut = some i
def Seen (vs : List Loc) (P : Loc → Loc → Prop) := ∃ a b, Consecutive vs a b ∧ P a b

variable {x : Data} {J : Inputs} {τ : Params}
  {d : Bool} {c : Cut} {a b : Loc}

theorem sorted (dir : BareDirection τ J x d) (ok : J.Legal) :
    (x.lane d).Pairwise (fun v w => (v.eval τ).1 < (w.eval τ).1) := by
  have ord := upperChain_increasing (J.side d).toFinset
  rw [←ok.side_canonical d,←dir.source,List.pairwise_map] at ord
  exact ord

theorem enter_of (ord : (x.lane d).Pairwise (fun v w => (v.eval τ).1 < (w.eval τ).1))
    (ma : a ∈ x.lane d) (neLeft : a.shortcut ≠ some c.addr)
    (run : ∀ v ∈ x.lane d, v.shortcut = some c.addr ↔
      (v.eval τ).1 ∈ Set.Ioo (a.eval τ).1 (b.eval τ).1)
    (inside : ∃ v ∈ x.lane d, v.shortcut = some c.addr) :
    ∃ u, Consecutive (x.lane d) a u ∧ enter c.addr a u := by
  obtain ⟨v,mv,mark⟩ := inside
  have mid := (run _ mv).mp mark
  obtain ⟨pre,post,cut⟩ := List.append_of_mem ma
  have tail : v ∈ post := by
    rw [cut] at ord mv
    rcases List.mem_append.mp mv with m|m
    · exact (mid.1.not_ge ((List.pairwise_append.mp ord).2.2 _ m a List.mem_cons_self).le).elim
    rcases List.mem_cons.mp m with rfl|m
    · exact (lt_irrefl _ mid.1).elim
    exact m
  cases post with
  | nil => contradiction
  | cons u us =>
    rw [cut] at ord
    obtain ⟨ahead,rest⟩ := List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1
    have le : (u.eval τ).1 ≤ (v.eval τ).1 := by
      rcases List.mem_cons.mp tail with rfl|m
      · exact le_rfl
      exact ((List.pairwise_cons.mp rest).1 _ m).le
    have pair : Consecutive (x.lane d) a u := ⟨_,_,cut⟩
    have hit := (run _ pair.mem.2).mpr ⟨ahead _ List.mem_cons_self,le.trans_lt mid.2⟩
    exact ⟨_,pair,fun eq => neLeft (eq.trans hit),hit⟩

theorem leave_of (ord : (x.lane d).Pairwise (fun v w => (v.eval τ).1 < (w.eval τ).1))
    (mb : b ∈ x.lane d) (neRight : b.shortcut ≠ some c.addr)
    (run : ∀ v ∈ x.lane d, v.shortcut = some c.addr ↔
      (v.eval τ).1 ∈ Set.Ioo (a.eval τ).1 (b.eval τ).1)
    (inside : ∃ v ∈ x.lane d, v.shortcut = some c.addr) :
    ∃ u, Consecutive (x.lane d) u b ∧ leave c.addr u b := by
  obtain ⟨v,mv,mark⟩ := inside
  have mid := (run _ mv).mp mark
  obtain ⟨pre,post,cut⟩ := List.append_of_mem mb
  have lead : v ∈ pre := by
    rw [cut] at ord mv
    rcases List.mem_append.mp mv with m|m
    · exact m
    rcases List.mem_cons.mp m with rfl|m
    · exact (lt_irrefl _ mid.2).elim
    exact (mid.2.not_ge ((List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 _ m).le).elim
  cases pre using List.reverseRecOn with
  | nil => contradiction
  | append_singleton pre u =>
    have pair : Consecutive (x.lane d) u b := ⟨pre,post,by simpa using cut⟩
    rw [cut] at ord
    have step := (List.pairwise_append.mp ord).2.2 u (by simp) b List.mem_cons_self
    have le : (v.eval τ).1 ≤ (u.eval τ).1 := by
      rcases List.mem_append.mp lead with m|m
      · exact ((List.pairwise_append.mp (List.pairwise_append.mp ord).1).2.2 _ m _ (by simp)).le
      simp at m
      rw [m]
    have hit := (run _ pair.mem.1).mpr ⟨mid.1.trans_le le,step⟩
    exact ⟨_,pair,fun eq => neRight (eq.symm.trans hit),hit⟩

theorem bracket (dir : BareDirection τ J x d) (ok : J.Legal) (mc : c ∈ x.cuts d) :
    Seen (x.lane d) (enter c.addr) ∧ Seen (x.lane d) (leave c.addr) := by
  obtain ⟨a,b,ma,mb,ca,cb,_,_,inside,run⟩ := dir.brackets c mc
  obtain ⟨u,p,e⟩ := enter_of (sorted dir ok) ma ca run inside
  obtain ⟨v,q,l⟩ := leave_of (sorted dir ok) mb cb run inside
  exact ⟨⟨_,_,p,e⟩,⟨_,_,q,l⟩⟩

end Ends

end DCH.Unified.Merger.SpineCore.Init
