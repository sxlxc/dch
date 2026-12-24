module

public import DCH.Merger.Machine.ScanPivotNativeAnchorBridge
import Mathlib.Tactic

/-! The lower endpoint of the tangent search is either a retained support or the old incoming bridge. -/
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

namespace Zig.Anchor
open March Memo Glide
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}
theorem prepare (dis : exclusive I) (m : Law I f) (hp : p∈I.side d) (hy : y∈I.side d)
    (cut : I.visible=left++p::right) (vp : p∈I.visible) (vy : y∈I.visible) (step : p.1<y.1) :
    Start (I.side (!d)) (seeded I f left p) p y := by
  let F := seeded I f left p
  have same : prior F y=prior f y := seeded_y (fun eq => step.ne' (congrArg Prod.fst eq))
  change Start (I.side (!d)) F p y
  constructor
  cases eq : prior F y with
  | none =>
    cases prev : prior F p with
    | none => left;exact ⟨by simp [cursor,eq,prev],rfl,rfl⟩
    | some x =>
      have ⟨mx,sup⟩ := seeded_holds dis m hp cut (show x∈prior F p from prev)
      right
      exact ⟨x,by simp [cursor,eq,prev],(move_lower mx sup vp vy step).1,
        by simp [rank,prev],by simp [rank,eq]⟩
  | some z =>
    have ⟨mz,below⟩ := held dis m hy (show z∈prior f y from same.symm.trans eq)
    right
    refine ⟨z,by simp [cursor,eq],old_lower mz below,?_,by simp [rank,eq]⟩
    cases prev : prior F p with
    | none => simp [rank,prev]
    | some x =>
      have ⟨mx,sup⟩ := seeded_holds dis m hp cut (show x∈prior F p from prev)
      obtain ⟨low,strong⟩ := move_lower mx sup vp vy step
      simp only [rank,prev,Option.map_some,Option.getD_some]
      exact prefix_mono (le_of_not_gt (fun lt =>
        (strong _ mz lt).not_ge ((dual_le_left low.below _).mp
          (below.2 x (subset_upperClosure _ (List.mem_toFinset.mpr mx))))))


def front (g : Bool) : Small := .seq (load 5 5 7) (.branch (.equal 7 0) (follow 9 g) .skip)

theorem front_exec (g : Bool) (st : Staged w I dir l r A B loc seen) (heap : s.heap=w.heap)
    (root : s.reg 9=.ptr dir) (zero : s.reg 0=.nil)
    (hit : s.reg 5=.ptr (loc p))
    (link : FingerTree.Code.read w.heap (loc p) 5=some (Publish.encode loc edge)) :
    (front g).exec s=some (s.put 7 (Publish.encode loc (edge <|> (I.side g).head?))) := by
  let b := s.put 7 (Publish.encode loc edge)
  have first : (load 5 5 7).exec s=some b := load_exec hit (heap ▸ link)
  cases eq : edge with
  | none =>
    have empty : (Comparison.equal 7 0).target b=some true := by
      simp [b,Comparison.target,Store.put,eq,zero,Publish.encode]
    have go := follow_start (s:=b) g st heap root zero
    simp only [front,Script.exec,first,Option.bind_some,empty,↓reduceIte,go]
    simp [b,Store.put]
  | some x =>
    have test : (Comparison.equal 7 0).target b=some false := by
      simp [b,Comparison.target,Store.put,eq,zero,Publish.encode]
    simp only [front,Script.exec,first,Option.bind_some,test,Bool.false_eq_true,↓reduceIte]
    simp [b,eq]

end Zig.Anchor

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
