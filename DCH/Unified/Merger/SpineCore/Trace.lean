module
public import DCH.Unified.Merger.SpineCore.Sharp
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

def useRay (mid rev : Bool) := !mid && !rev
def direction (mid d : Bool) := mid || !d
def takeNext (mid d rev : Bool) := !mid && (d != rev)

def Test (τ : Params) (A : Inputs) (b mid d : Bool) (query : Point) (z : SiteData)
    (halt rev : Bool) :=
  ∃ side H, ∃ e : SiteEnd (Stu A side) (Stu A (!side)) H,
    (Pin.edge d z).matches τ d e ∧ (side == b) = rev ∧
    (decide (Across (direction mid d) query (Compare.place d (useRay mid rev) e)) != mid) = halt

def head (l : List SiteData) := front (l.map SiteData.addr)
def backPtr (l : List SiteData) := optPtr (l.getLast?.map SiteData.addr)
def follow (d : Bool) (l r : List SiteData) := if d then head r else backPtr l

inductive Trace (x : Data) (τ : Params) (A : Inputs) (b mid d : Bool) (query : Point) :
    ℕ → Word → Word → Prop
  | done {l r : List SiteData} {z : SiteData} {rev : Bool} {n : ℕ} (cut : spine x = l ++ z::r)
      (test : Test τ A b mid d query z true rev) :
      Trace x τ A b mid d query (n+1) (.ptr z.addr) (if takeNext mid d rev then head r else .ptr z.addr)
  | step {l r : List SiteData} {z : SiteData} {rev : Bool} {n : ℕ} {w : Word} (cut : spine x = l ++ z::r)
      (test : Test τ A b mid d query z false rev)
      (rest : Trace x τ A b mid d query n (follow d l r) w) :
      Trace x τ A b mid d query (n+1) (.ptr z.addr) w

theorem Test.pivot (m : Model τ A I x c) (mz : z ∈ spine x)
    (res : c.hi z ≤ query.1 ↔ halt = false) :
    ∃ rev, Test τ A b true true query z halt rev := by
  obtain ⟨e,match_,col⟩ := m.endpoint mz rfl true
  change c.hi z = _ at col
  refine ⟨_,_,_,e,match_,rfl,?_⟩
  rw [col] at res
  cases halt <;> simp_all [Across,direction,Compare.place,useRay]

theorem Test.reverse (m : Model τ A I x c) (mz : z ∈ spine x) (pol : z.polarity = b)
    (res : key d (Pin.column c d z) ≤ key d query.1 ↔ halt = true) :
    Test τ A b false d query z halt true := by
  obtain ⟨e,match_,col⟩ := m.endpoint mz pol d
  rw [col] at res
  refine ⟨_,_,e,match_,by simp,?_⟩
  cases d <;> simp [Across,direction,Compare.place,useRay] at *
  all_goals rw [Bool.eq_iff_iff];simpa [key] using res

theorem Test.fw {H : Finset Shortcut} {e : SiteEnd (Stu A (!b)) (Stu A b) H}
    (match_ : (Pin.edge d z).matches τ d e)
    (res : key d (face d e).1 ≤ key d query.1 ↔ halt = true) :
    Test τ A b false d query z halt false := by
  have aux {j : Bool} {e : SiteEnd (Stu A j) (Stu A (!j)) H} (eq : (j == b) = false)
      (me : (Pin.edge d z).matches τ d e)
      (hr : key d (face d e).1 ≤ key d query.1 ↔ halt = true) :
      Test τ A b false d query z halt false := by
    refine ⟨_,_,e,me,eq,?_⟩
    rw [Bool.eq_iff_iff]
    cases d <;> simpa [key,face,Across,direction,Compare.place,useRay] using hr
  cases b <;> exact aux (j:=!_) rfl match_ res

end Seek

end DCH.Unified.Merger.SpineCore
