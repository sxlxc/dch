module
public import DCH.Unified.Merger.DisjointCoreWindow.SideLists
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace SideQueue

open FingerTree24Mut (Step)
open Cursor (opposite evens)

def head (d : Bool) : Port := if d then 2 else 1

def putSite (i : Port) (d closed : Bool) : Step 124 10 := .seqList [
  .const ((d.toNat + 2 * closed.toNat : ℕ) : ℝ) 4,
  .write i 6 4,.write i 9 (head d),.copy i (head d)]

def branch (yes no : Step 124 10) : List ℝ → Step 124 10
  | [] => no
  | n::ns => .seq (.const n 4) (.ifEq 3 4 yes (branch yes no ns))

def closedCodes : List ℝ := [2,3,6,7,10,11,14,15]

def route (i : Port) : Step 124 10 :=
  let choose := fun d => branch (putSite i d true) (putSite i d false) closedCodes
  .seq (.read i 6 3) (branch (choose false) (choose true) evens)

def EqualOff (s t : State) (j : Port) :=
  t.heap = s.heap ∧ ∀ k, k ≠ j → t.reg k = s.reg k

theorem branch_exec (s : State) (yes no : Step 124 10) (ns : List ℝ) :
    ∃ u, EqualOff s u 4 ∧ (branch yes no ns).exec s =
      (if opposite (s.reg 3) ns then yes else no).exec u := by
  induction ns generalizing s with
  | nil => exact ⟨s,⟨rfl,fun _ _ => rfl⟩,rfl⟩
  | cons n ns ih =>
    let v := s.put 4 (.scalar n)
    have keep : EqualOff s v 4 := ⟨rfl,fun _ e => Function.update_of_ne e ..⟩
    have eq : v.reg 3 = s.reg 3 := rfl
    have code : v.reg 4 = .scalar n := rfl
    change ∃ u, EqualOff s u 4 ∧
      (if v.reg 3 = v.reg 4 then yes.exec v else (branch yes no ns).exec v) = _
    rw [eq,code]
    by_cases hit : s.reg 3 = .scalar n
    · exact ⟨v,keep,by simp [opposite,hit]⟩
    obtain ⟨u,off,ev⟩ := ih v
    rw [eq] at ev
    exact ⟨u,⟨off.1.trans keep.1,fun k ne => (off.2 k ne).trans (keep.2 k ne)⟩,
      by simp [hit,ev,opposite]⟩

theorem closed_flags (z : SiteData) : opposite z.flags closedCodes = z.closed := by
  simp only [SiteData.flags]
  generalize z.closed = c
  generalize z.polarity = p
  generalize z.leftUsed = l
  generalize z.rightUsed = r
  cases c <;> cases p <;> cases l <;> cases r <;> norm_num [opposite,closedCodes,Bool.toNat]

variable {s : State} {z : SiteData} {i : Port} {p q a b w : Word}

theorem route_exec (cur : s.reg i = .ptr z.addr)
    (rd : s.heap.lookup z.addr = some (siteRow z p q a b w)) :
    ∃ u, u.heap = s.heap ∧ (∀ k, k ≠ 3 → k ≠ 4 → u.reg k = s.reg k) ∧
      (route i).exec s = (putSite i z.polarity z.closed).exec u := by
  let v := s.put 3 z.flags
  let choose := fun d => branch (putSite i d true) (putSite i d false) closedCodes
  have read : (Step.read i 6 3).exec s = some v := by simp [Step.exec,cur,rd];rfl
  obtain ⟨y,keep,first⟩ := branch_exec v (choose false) (choose true) evens
  have flag : v.reg 3 = z.flags := rfl
  rw [flag,Cursor.opposite_flags,show (if (!z.polarity) then choose false else choose true) =
    choose z.polarity by cases z.polarity <;> rfl] at first
  obtain ⟨u,same,second⟩ := branch_exec y (putSite i z.polarity true)
    (putSite i z.polarity false) closedCodes
  rw [keep.2 3 (by decide),flag,closed_flags] at second
  refine ⟨u,same.1.trans keep.1,fun k e n => (same.2 k n).trans
    ((keep.2 k n).trans (Function.update_of_ne e ..)),?_⟩
  rw [route,Step.exec,read,Option.bind_some,first]
  unfold choose at *
  rw [second]
  cases z.closed <;> rfl

end SideQueue
end DCH.Unified.Merger.DisjointCoreWindow
