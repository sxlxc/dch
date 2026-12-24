module

public import DCH.Unified.Merger.DirectLinks.Layout
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

open MergerInit (source)
open MergerReplaceCycle.Shared (Route)

/-- Physical enumeration of one side, including the two guards at either end.
The splitter items are the bottom-level fingers in source order. -/
structure Lane (h : Rows 10) (I : Inputs) (side : Bool) (xs : List Site) : Prop where
  points : xs.map Site.point = I.side side
  path : Path h xs
  tagged : ∀ a ∈ xs, fieldAt h a.addr 2 = .ptr a.cache ∧
    SymbolicApply.TaggedPointRow h a.cache ⟨a.point,Seed.label side⟩
  search : ∃ g i j k l, Seed.Contains g h ∧
    Bypass.Paired g (source I side) (i :: j :: xs.map Site.node ++ [k,l])
  splitter : ∃ w items p tree, Seed.Contains tree h ∧ Splitter.OpenShape w items p tree ∧
    Seed.Payloads h side (I.side side) items ∧ items.map FingerTree24Mut.Item.addr = xs.map Site.leaf

def Linked (h : Rows 10) (xs ys : List Site) :=
  DLL h 3 1 .nil (xs.map Site.addr) ∧
  ∀ a ∈ xs, TwinAt h a ys ∧ fieldAt h a.addr 5 = .ptr a.node ∧
    fieldAt h a.addr 6 = .ptr a.leaf ∧
    (fieldAt h a.addr 7 = .nil ∨ ∃ i sc, fieldAt h a.addr 7 = .ptr i ∧
      SymbolicCreate.SymShortcutRow h i sc)

structure Roots (h : Rows 10) (dir : ℕ) (xs ys : List Site) : Prop where
  access : ∃ root row, Route h dir root ∧ h.lookup root = some row ∧
    row 0 = front xs ∧ row 1 = front ys

structure DirectLocatorInv (d : Directory) (dir : ℕ) (I : Inputs) (loc : LocatorTable)
    (phi : ℕ) (h : Rows 10) : Prop where
  layout : ∃ raw xs ys, PhysRep d dir I loc phi raw ∧ Overlay raw h (xs ++ ys) ∧
    Roots h dir xs ys ∧ Lane raw I false xs ∧ Lane raw I true ys ∧
    Linked h xs ys ∧ Linked h ys xs ∧
    (∀ p ∈ I.visible, ∃ a ∈ xs ++ ys, a.point = p ∧ a.addr = loc.locate p) ∧
    DLL h 8 9 .nil (I.visible.map loc.locate) ∧
    (∀ a ∈ xs ++ ys, ∀ r, raw.lookup a.addr = some r → r 0 = .ptr (d.base a.point)) ∧
    (∀ a ∈ xs ++ ys, a.node ∉ addresses (xs ++ ys) ∧ a.leaf ∉ addresses (xs ++ ys))

namespace DirectLocatorInv
variable {d d' : Directory} {dir phi : ℕ} {I : Inputs} {loc : LocatorTable}
    {h : Rows 10} (a : DirectLocatorInv d dir I loc phi h)
include a

theorem legal : I.Legal := by
  obtain ⟨_,_,_,rep,_⟩ := a.layout
  exact rep.legal

theorem valid_loc : loc.Valid I := by
  obtain ⟨_,_,_,rep,_⟩ := a.layout
  exact rep.valid_loc

theorem live_space : h.keys.card ≤ C * (1+I.left.length+I.right.length) := by
  obtain ⟨_,_,_,rep,o,_⟩ := a.layout
  rw [o.keys];exact rep.live_space

theorem base_disjoint :
    (∀ q ∈ I.points, d.base q ∉ h.keys) ∧ Set.InjOn d.base (↑I.points : Set Point) := by
  obtain ⟨_,_,_,rep,o,_⟩ := a.layout
  rw [o.keys];exact rep.base_disjoint

theorem locator_base : ∀ q ∈ I.visible, ∃ r, h.lookup (loc.locate q) = some r ∧
    r 0 = .ptr (d.base q) := by
  obtain ⟨_,_,_,rep,o,_⟩ := a.layout
  intro q m
  obtain ⟨r,l,b⟩ := rep.locator_base q m
  obtain ⟨v,k,e⟩ := o.low l
  exact ⟨v,k,(e 0 (by decide)).trans b⟩

theorem closed_ptrs : ∀ i row, h.lookup i = some row → ∀ f : Fin 10, ∀ j, row f = .ptr j →
    j ∈ h.keys ∨ ∃ q ∈ I.points, j = d.base q := by
  obtain ⟨_,_,_,rep,o,_⟩ := a.layout
  exact o.sealed rep.closed_ptrs

theorem rep_congr_dir (same : ∀ q ∈ I.points, d'.base q = d.base q) :
    DirectLocatorInv d' dir I loc phi h := by
  obtain ⟨g,xs,ys,rep,o,rt,l,r,x,y,vis,dll,base,sep⟩ := a.layout
  refine ⟨g,xs,ys,rep.rep_congr_dir same,o,rt,l,r,x,y,vis,dll,?_,sep⟩
  intro z m v lk
  have hit : z.point ∈ I.points := by
    rcases List.mem_append.mp m with u|u
    · exact Tie.side_in (d:=false) (l.points ▸ List.mem_map_of_mem u)
    exact Tie.side_in (d:=true) (r.points ▸ List.mem_map_of_mem u)
  rw [same _ hit]; exact base z m _ lk

end DirectLocatorInv

end DCH.Unified.Merger.DirectLinks
