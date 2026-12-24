module
public import DCH.Unified.Merger.SpineFront.Run
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

abbrev Bracket := DisjointCore.Bracket

def Definitions (h : Heap) (c : Cut) :=
  h.lookup c.left.cache = some (cutPointRow c.left.point) ∧
  h.lookup c.right.cache = some (cutPointRow c.right.point)

def LiveCache (g : Heap) (v : Loc) := ∃ q, g.lookup v.cache = some q ∧ q 6 = .ptr v.addr

def SurvivingCutPins (data : Data) (ext : Heap) :=
  ∀ d, ∀ c ∈ data.cuts d, Definitions ext c ∧
    ∃ a b, Bracket (data.lane d) c a b ∧
      (∃ left right, ext.lookup a.cache = some left ∧ ext.lookup b.cache = some right ∧
        left 6 = .ptr a.addr ∧ right 6 = .ptr b.addr) ∧
      ∃ row, ext.lookup c.addr = some row ∧ row 0 = .ptr c.left.cache ∧
        row 1 = .ptr c.right.cache ∧ row 8 = .ptr a.cache ∧ row 9 = .ptr b.cache

theorem SurvivingCutPins.endpoints {x : Data} {h : Heap}
    (pins : SurvivingCutPins x h) : CutEndpoints x h := by
  intro d c m
  obtain ⟨_,a,b,br,_,row,lk,_,_,l,r⟩ := pins d c m
  exact ⟨a,b,br,row,lk,l,r⟩

end DCH.Unified.Merger.SpineFront
