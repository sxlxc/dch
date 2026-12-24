module

public import DCH.Merger.Machine.ScanPivotNativeGlideAccounting
import Mathlib.Tactic

/-! Before comparing the sources, replace the contact by its predecessor exactly when they share a tangent face. -/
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

namespace Zig.Swing
open March Memo
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}

variable {b : Point}

theorem previous (site : Slice J left arc right g ((P++[z])++[x]) Q y)
    (head_ : Head J g y ((P++[z])++[x])) (earlier : b∈J.side g)
    (low : left.getLast?=some b) (pass : Tangent.test y x b)
    (flat : ¬Scan.strictTurn z x y) :
    Good left.getLast? P.getLast? z y := by
  have mx := site.candidates x (by simp)
  have mz := site.candidates z (by simp)
  have cap : Ceiling (J.side g) y (some x) := by simpa using head_.cap
  have ord := (List.pairwise_append.mp site.increasing)
  have zx := ord.2.2 _ (show z∈P++[z] by simp) _ List.mem_cons_self
  have zy := zx.trans cap.1
  have sup := (dual_le_left zx _).mp ((dual_eq_slope cap.1).le.trans
    (cap.2 _ (subset_upperClosure _ (List.mem_toFinset.mpr mz))))
  have eq : edgeSlope x y=edgeSlope z x := le_antisymm sup
    ((div_le_div_iff₀ (sub_pos.mpr zx) (sub_pos.mpr cap.1)).mpr (not_lt.mp flat))
  have line : edgeSlope z y=edgeSlope x y := by
    have step : dual z (edgeSlope x y)=dual y (edgeSlope x y) := by
      rw [←dual_eq_slope cap.1,eq,dual_eq_slope zx]
    exact le_antisymm ((dual_le_right zy _).mp step.le) ((dual_le_left zy _).mp step.ge)
  refine ⟨zy,?_,?_⟩
  · rw [low]
    rintro t ht
    obtain rfl : b=t := Option.some.inj ht
    have lt : b.1<z.1 := by
      obtain ⟨tail,cut⟩ := site.other
      have inc := (BaseChain.of_canonical (site.ok.side_canonical g)).increasing
      rw [cut] at inc earlier
      rcases List.mem_append.mp earlier with prior|beyond
      · rcases List.mem_append.mp prior with h|last
        · rcases List.mem_append.mp h with before|same
          · exact (List.pairwise_append.mp ord.1).2.2 _ before _ List.mem_cons_self
          · exact False.elim (flat ((List.mem_singleton.mp same) ▸ pass.2))
        · exact False.elim (pass.1.ne (congrArg Prod.fst (List.mem_singleton.mp last)))
      · exact False.elim (pass.1.not_gt ((List.pairwise_append.mp inc).2.2 _ (by simp) _ beyond))
    have lt' : edgeSlope x y<edgeSlope b x :=
      (div_lt_div_iff₀ (sub_pos.mpr cap.1) (sub_pos.mpr pass.1)).mpr pass.2
    have strict : edgeSlope z y<edgeSlope b z := by
      rw [←dual_lt_left lt,dual_eq_slope zy,line,←dual_eq_slope cap.1,dual_lt_left pass.1]
      exact lt'
    exact ⟨lt,(div_lt_div_iff₀ (sub_pos.mpr zy) (sub_pos.mpr lt)).mp strict⟩
  · intro w hw
    have before := List.mem_of_mem_getLast? hw
    have wz := (List.pairwise_append.mp ord.1).2.2 _ before _ List.mem_cons_self
    have high : z∈upperVertices (J.side g).toFinset := by
      apply mem_upperChain.mp;rw [←site.ok.side_canonical];exact mz
    have turn_ := upperVertex_slopes high (List.mem_toFinset.mpr (site.candidates _ (by simp [before])))
      (List.mem_toFinset.mpr mx) wz zx
    apply (div_lt_div_iff₀ (sub_pos.mpr zy) (sub_pos.mpr wz)).mp
    exact (line.trans eq).trans_lt turn_

end Zig.Swing

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
