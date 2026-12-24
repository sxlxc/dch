module

public import DCH.Unified.Merger.DirectLinks.Neighborhood
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

open Splice

theorem successor {h : Rows 10} {xs : List Site} {a : Site} {w : Word}
    (dll : DLL h 3 1 w (xs.map Site.addr)) (m : a ∈ xs) (nd : (xs.map Site.point).Nodup) :
    fieldAt h a.addr 1 = .nil ∨ ∃ b ∈ xs, b.point ≠ a.point ∧ fieldAt h a.addr 1 = .ptr b.addr := by
  induction xs generalizing w with
  | nil => contradiction
  | cons b xs ih =>
    obtain ⟨_,nx,tl⟩ := dll
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp m with rfl|m
    · cases xs with
      | nil => exact .inl nx
      | cons c xs =>
        exact .inr ⟨c,.tail _ (.head _),fun e => nd.1 (List.mem_map.mpr ⟨c,.head _,e⟩),nx⟩
    exact (ih tl m nd.2).imp_right (fun ⟨z,k,y⟩ => ⟨z,.tail _ k,y⟩)

def Stable (d : Directory) (I J : Inputs) (loc : LocatorTable) (h : Rows 10) :=
  ∀ q ∈ I.visible, q ∈ J.visible →
    ∃ r, h.lookup (loc.locate q) = some r ∧ r 0 = .ptr (d.base q)

def Other (s : State) (h old : Rows 10) (shared : Prop) :=
  (¬ shared ∧ s.reg 20 = .nil) ∨
  (shared ∧ s.reg 20 ≠ .nil ∧ ∃ i r, s.reg 16 = .ptr i ∧ h.lookup i = some r ∧
    Inside h (r 1) ∧ Inside h (s.reg 30) ∧ ∃ j, s.reg 20 = .ptr j ∧ s.reg 30 = fieldAt old j 3 ∧
      s.reg 31 = fieldAt old j 5 ∧ s.reg 32 = fieldAt old j 7)

structure Facts (d : Directory) (I : Inputs) (loc : LocatorTable) (side : Bool) (p : Point)
    (L : List Point) (old frame : Rows 10) (s : State)
    (live : Rows 10) (cs : List Cell) (ls bs rs : List ℕ) : Prop where
  heap : Seed.Contains live s.heap
  stable : Stable d I (I.replace side p L) loc live
  incoming : Back.Incoming s side (first cs (s.reg 22))
  cross : Back.Cross s.heap ls bs rs
  start : s.reg 28 = Search.back ls
  stop : s.reg 29 = Search.front rs
  links : Splice.Linked s.heap (s.reg 22) cs
  pts : cs.map Cell.point = L
  nd : (cs.map Cell.addr).Nodup
  diff : ∀ i ∈ cs.map Cell.addr, Word.ptr i ≠ s.reg 22
  len : bs.length = cs.length
  mem : ∀ i ∈ cs.map Cell.addr, i ∈ live.keys
  next : Inside live (s.reg 22)
  other : Other s live old (p ∈ I.side (!side))
  based : Based d cs
  track : ∃ k, s.heap = live ∪ (k ∪ frame) ∧ live.Disjoint (k ∪ frame) ∧
    k.Disjoint frame ∧ (live ∪ k).keys.card + 3 = old.keys.card + 3*L.length ∧
    Bypass.Paired k (MergerInit.source (I.replace side p L) side) (ls ++ bs ++ rs)
  hull : Inside live (s.reg 26) ∧ Inside live (s.reg 27)
  core : p ∉ I.side (!side) → ∃ root ∈ live.keys, s.reg 18 = .ptr root
  covered : ∀ q ∈ (I.replace side p L).visible, ∃ i r,
    live.lookup i = some r ∧ r 0 = .ptr (d.base q)

variable {d : Directory} {I : Inputs} {dir : ℕ} {loc : LocatorTable} {side : Bool}
    {p : Point} {L : List Point} {s : State} {h g f : Rows 10} {xs ys : List Site}
    {root : ℕ} {a : Site}

theorem View.after (v : View d dir I loc side h root xs ys) (legal : I.Legal) (ma : a ∈ xs)
    (live : ∀ b ∈ xs, b.point ≠ a.point → b.addr ∈ g.keys) :
    Inside g (fieldAt h a.addr 1) := by
  have nd : (xs.map Site.point).Nodup := by
    rw [v.left]
    exact (BaseChain.of_canonical (legal.side_canonical side)).increasing.imp
      (fun lt eq => lt.ne (congrArg Prod.fst eq))
  exact (successor v.x.1 ma nd).imp_right (fun ⟨b,m,n,e⟩ => ⟨_,live b m n,e⟩)

theorem extendLinks {cs : List Cell} {w : Word} (a : Splice.Linked h w cs)
    (inc : Seed.Contains h g) : Splice.Linked g w cs := by
  induction cs with
  | nil => trivial
  | cons b cs ih =>
    obtain ⟨⟨r,k,t⟩,tl⟩ := a
    exact ⟨⟨_,inc _ _ k,t⟩,ih tl⟩

end DCH.Unified.Merger.DirectLinks
