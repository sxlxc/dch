module

public import DCH.Merger.Machine.ScanPivotNativeTrimSeed
import Mathlib.Tactic

/-! Branch on the endpoint’s actual source tag and reuse the updated right source guard. A null source guard falls back to the directory’s ordinary tail handle. -/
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

namespace Zig.Trim
open March
variable {x y z q : Point} {edge barrier : Option Point} {P Q seen skipped U V : List Point} {t : Local}

variable {g : Bool}

theorem select_exec (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (site : Seeded J d U L V left arc right g Q y) (split : J.side d=bounded U L V++V.tail)
    (cur : s.reg 1=.ptr (loc y)) (nil_ : s.reg 0=.nil) (root : s.reg 9=.ptr dir)
    (link : Link w.heap loc V (s.reg 8)) :
    ∃t,(select_ d).exec s=some t ∧ Tangent.Frame s t ∧ t.reg 1=s.reg 1 ∧
      t.reg 7=Publish.encode loc (prefixOf J d g U L V).getLast? := by
  obtain ⟨val,read,owner⟩ := Mark.members st y site.site.visible d
  let m := s.put 3 val
  have a : (load 1 (SharedHandle.side d) 3).exec s=some m := load_exec cur (heap ▸ read)
  have test : (Comparison.equal 3 0).target m=some (decide (d=g)) := by
    by_cases same : d=g
    · have none_ : val=.nil := by
        by_contra ne
        exact distinct site.site.dis (show y∈J.side g from same ▸ owner.mp ne) site.site.own_y rfl
      simp [Comparison.target,m,Store.put,nil_,same,none_]
    · have opp : d=(!g) := by cases d <;> cases g <;> simp_all
      have ne : val≠.nil := owner.mpr (opp ▸ site.site.own_y)
      simp [Comparison.target,m,Store.put,nil_,same,ne]
  let t := m.put 7 (Publish.encode loc (prefixOf J d g U L V).getLast?)
  have normal := outer_exec (s:=m) st heap site.site cur nil_ root
  refine ⟨t,?_,⟨rfl,?_⟩,rfl,rfl⟩
  · simp only [select_,Script.exec,a,Option.bind_some,test]
    by_cases same : d=g
    · subst g
      rcases link with ⟨empty,zero⟩|⟨q,i,edge,pos,field⟩
      · have eq : J.side d=bounded U L V := by simpa [empty] using split
        have check : (Comparison.equal 8 0).target m=some true := by
          simp [Comparison.target,m,Store.put,nil_,zero]
        simp [check,normal,t,prefixOf,eq]
      · have check : (Comparison.equal 8 0).target m=some false := by
          simp [Comparison.target,m,Store.put,nil_,pos]
        have b : (load 8 2 7).exec m=some (m.put 7 (.ptr (loc q))) :=
          load_exec (i:=i) pos (by change FingerTree.Code.read s.heap _ _=_;rw [heap];exact field)
        simp [check,b,t,prefixOf,bounded,edge,Publish.encode]
    · simp [same,normal,t,prefixOf]
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl <;> rfl

end Zig.Trim

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
