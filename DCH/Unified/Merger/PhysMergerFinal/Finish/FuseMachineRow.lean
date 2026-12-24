module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseMachineStep
import Mathlib.Tactic

/-! Read the ordinary site links and cache a header while the two adjacent jobs run. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Machine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



open Seek
variable {s0 s1 : Board} {job : Job} {z y : SiteData} {stop next : Word}
  {zs : List SiteData}

/-- The fields actually followed on the published spine. -/
structure Header (h : Heap) (z : SiteData) (next : Word) : Prop where
  site : ∃ row, h.lookup z.addr = some row ∧ row 2 = .ptr z.lo.addr ∧
    row 3 = .ptr z.hi.addr ∧ row 8 = next
  lo : ∃ row, h.lookup z.lo.addr = some row ∧ row 1 = .ptr z.lo.vertex.cache ∧
    row 4 = .ptr z.lo.vertex.addr
  hi : ∃ row, h.lookup z.hi.addr = some row ∧ row 0 = .scalar z.hi.kind.code ∧
    row 1 = .ptr z.hi.vertex.cache
  side : Slot h z.lo.vertex.addr 4 (TieBookWrapper.bit z.polarity)

def cursor (stop : Word) : List SiteData → Word
  | [] => stop
  | z::_ => .ptr z.addr

def Headers (h : Heap) (stop : Word) (all : List SiteData) :=
  ∀ pre z zs, all = pre ++ z::zs → Header h z (cursor stop zs)

structure Queued (root : ℕ) (stop : Word) (zs : List SiteData) (s : Board) : Prop where
  tag : s.reg (low 2) = .ptr root
  first : s.reg (high 0) = cursor stop zs
  until_ : s.reg (high 1) = stop

structure RowState (z : SiteData) (stop next : Word) (s : Board) : Prop where
  first : s.reg (high 0) = .ptr z.addr
  until_ : s.reg (high 1) = stop
  next_ : s.reg (high 2) = next
  kind : s.reg (high 5) = .scalar z.hi.kind.code
  side : s.reg (high 6) = TieBookWrapper.bit z.polarity
  two : s.reg (high 7) = .scalar 2
  one : s.reg (high 8) = .scalar 1

theorem RowState.pass (a : RowState z stop next s0) (e : persist s1 = persist s0) :
    RowState z stop next s1 :=
  ⟨(congrFun e 0).trans a.first,(congrFun e 1).trans a.until_,(congrFun e 2).trans a.next_,
    (congrFun e 5).trans a.kind,(congrFun e 6).trans a.side,(congrFun e 7).trans a.two,
    (congrFun e 8).trans a.one⟩

def beginRow : Short := .seqList [
  .read (high 0) 2 (low 1),.read (high 0) 3 (low 0),
  .read (high 0) 8 (high 2),.copy (high 0) (high 3),
  .read (low 1) 1 (high 4),.read (low 0) 0 (high 5),
  .read (low 1) 4 (high 6),.read (high 6) 4 (high 6),
  .const 2 (high 7),.const 1 (high 8)]

theorem beginRow_runs (a : Queued root stop (z::zs) s0)
    (rd : Header s0.heap z (cursor stop zs)) :
    ∃ s1, (beginRow.toRoutine (low 8)).Runs s0 s1 22 s0.size ∧ s1.heap = s0.heap ∧
      RowState z stop (cursor stop zs) s1 ∧ Addressed (Fuse.inside z) root s1 := by
  obtain ⟨⟨_,p,u,v,w⟩,⟨_,l,c,b⟩,⟨_,r,k,_⟩,_,m,h⟩ := rd
  have i : s0.reg (high 0) = .ptr z.addr := a.first
  let t := (((s0.put (low 1) (.ptr z.lo.addr)).put (low 0) (.ptr z.hi.addr)).put
    (high 2) (cursor stop zs)).put (high 3) (.ptr z.addr)
  let q := ((t.put (high 4) (.ptr z.lo.vertex.cache)).put (high 5) (.scalar z.hi.kind.code)).put
    (high 6) (TieBookWrapper.bit z.polarity)
  let d := (q.put (high 7) (.scalar 2)).put (high 8) (.scalar 1)
  have exec : beginRow.exec s0 = some d := by
    simp +decide [beginRow,Step.seqList,Step.exec,Store.put,d,q,t,i,p,u,v,w,l,c,b,r,k,m,h]
  refine ⟨_,(Step.sound _ _ exec).1.mono (by decide) le_rfl,rfl,⟨?_,?_,?_,?_,?_,?_,?_⟩,
    ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩⟩
  all_goals simp +decide [d,q,t,Store.put,Fuse.inside,i,a.until_,a.tag]

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Machine
