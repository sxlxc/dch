module
public import DCH.Unified.Merger.SpineCore.ChordPool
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
variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {ss us : List SiteData} {v : SpliceView} {l r : Point} {own : SpliceView.AnchorOwners v}
  {a e p q : SiteEnd S V H} {table : CandidateTable S} {d : Bool} {y mid : ℝ}
  {A I : Inputs} {x : Data} {b : Bool} {c : Columns} {z : SiteData}
open Cross (Stu Model)
variable {w : History.Guarded τ S V T H L ss us v l r own} {query : Point} {bound : ℝ}
variable {k : Shortcut} {u : Point} {P : History.Pair τ S V H L ss us}

def Center (x : Data) (τ : Params) (A : Inputs) (b : Bool) (c : Columns)
    (u : Point) (pin : Word) :=
  ∃ z ∈ spine x, u.1 ∈ Ico (c.lo z) (c.hi z) ∧
    Trace x τ A b true true u 12 pin (.ptr z.addr)

theorem advance (m : Model τ A I x c) (hi : ∀ z ∈ (spine x).getLast?, u.1 < c.hi z)
    {pre post : List SiteData} (cut : spine x = pre ++ z::post)
    (low : c.lo z ≤ u.1) {pool : Finset ℝ} {n : ℕ} (small : pool.card ≤ n)
    (inc : ∀ a ∈ z::post, c.hi a ≤ u.1 → c.hi a ∈ pool) :
    ∃ a ∈ spine x, u.1 ∈ Ico (c.lo a) (c.hi a) ∧
      Trace x τ A b true true u (n+1) (.ptr z.addr) (.ptr a.addr) := by
  induction post generalizing z pre n pool with
  | nil =>
    have lt := hi z (by simp [cut])
    have mz : z ∈ spine x := by simp [cut]
    obtain ⟨_,test⟩ := Test.pivot (b:=b) (query:=u) (halt:=true) m mz (by simp [lt])
    exact ⟨_,mz,⟨low,lt⟩,.done cut test⟩
  | cons a rest ih =>
    have mz : z ∈ spine x := by simp [cut]
    rcases lt_or_ge u.1 (c.hi z) with lt|le
    · obtain ⟨_,test⟩ := Test.pivot (b:=b) (query:=u) (halt:=true) m mz (by simp [lt])
      exact ⟨_,mz,⟨low,lt⟩,.done cut test⟩
    have mem := inc z List.mem_cons_self le
    have pos := Finset.card_pos.mpr ⟨_,mem⟩
    cases n with
    | zero => omega
    | succ n =>
      have next : spine x = (pre++[z]) ++ a::rest := by simpa using cut
      have left := (m.shape.order.adjacent _ _ _ _ cut).ge.trans le
      have small' : (pool.erase (c.hi z)).card ≤ n := by rw [Finset.card_erase_of_mem mem];omega
      obtain ⟨v,mv,p,go⟩ := ih next left small' (by
        intro y my yl
        have ord := m.shape.order.sorted
        rw [cut] at ord
        have lt := ((List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 y my).trans_lt
          (m.shape.order.width _ (by simp [cut,my]))
        exact Finset.mem_erase.mpr ⟨lt.ne',inc _ (.tail _ my) yl⟩)
      obtain ⟨_,test⟩ := Test.pivot (b:=b) (query:=u) (halt:=false) m mz (by simp [le])
      exact ⟨_,mv,p,.step cut test go⟩

theorem locate_center (m : Model τ A I x c) (P : PairAt τ A x b)
    (span_ : u.1 ∈ Ico P.e.point.1 P.f.point.1) (mz : z ∈ spine x)
    (start : y ∈ Ico (c.lo z) (c.hi z)) (le : y ≤ u.1)
    (few : ∃ pool : Finset ℝ, pool.card ≤ 5 ∧ ∀ a ∈ spine x,
      c.hi a ∈ Ioc y u.1 → c.hi a ∈ pool) : Center x τ A b c u (.ptr z.addr) := by
  obtain ⟨pre,post,cut⟩ := List.append_of_mem mz
  obtain ⟨pool,small,inc⟩ := few
  obtain ⟨_,_,tiles,_,last⟩ := span (b:=b) m P rfl rfl
  refine advance m (fun a ma => (span_.2.trans_le last).trans_eq
    (Cross.last_eq tiles a ma).symm) cut (start.1.trans le) (n:=11) (small.trans (by decide)) ?_
  intro a ma h
  have n : a ∈ spine x := by rw [cut];exact List.mem_append_right _ ma
  refine inc _ n ⟨?_,h⟩
  rcases List.mem_cons.mp ma with rfl|mem
  · exact start.2
  have ord := m.shape.order.sorted
  rw [cut] at ord
  exact (start.2.trans_le ((List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 a mem)).trans
    (m.shape.order.width _ n)

end Seek

end DCH.Unified.Merger.SpineCore
