module

public import DCH.Merger.Machine.ScanPivotNativeDualHold
import Mathlib.Tactic

/-! Removing a blocker on the other side exposes no older unused entries. Its immediately following same-side point still blocks them. -/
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

namespace Zig.Dual
open March Memo Trim Glide Region Anchor
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

theorem available (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_) (h : Open I d p u) :
    (FreshZone target_ (!d) u).card≤(FreshZone I (!d) u).card+L.length := by
  obtain ⟨idle_,y,⟨high,left,right,cut⟩,_⟩ := h
  have off := was_exclusive away dis
  have vy := advance_guard cut (show y∈(y::right).head? from rfl)
  have keep : y≠p := fun eq => vy.2.ne' (congrArg Prod.fst eq)
  have adj : Adjacent (upperVertices I.points) p y :=
    (prev_iff (show I.visible=(left++[p])++y::right by simpa using cut)).mp (by simp)
  have part : FreshZone target_ (!d) u⊆FreshZone I (!d) u∪L.toFinset := by
    simp only [FreshZone,Bool.not_not]
    intro z hz
    obtain ⟨mem,no⟩ := Finset.mem_filter.mp hz
    rw [Solo.side_after] at mem
    rcases List.mem_append.mp (Anchor.splice_bounds.2 (List.mem_toFinset.mp mem)) with old|freshHit
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr old,?_⟩)
      rintro ⟨a,own,visible,le,lt⟩
      by_cases eq : a=p
      · subst a
        have next := adj.2.2.2 u (mem_upperChain.mp idle_.visible) lt
        have strict := next.lt_of_ne (fun id => distinct off high idle_.1
          (upperVertex_x_injective adj.2.1 (mem_upperChain.mp idle_.visible) id))
        exact no ⟨y,keep_side high keep,legal.survivors vy.1 keep,(le.trans_lt vy.2).le,strict⟩
      · exact no ⟨a,keep_side own eq,legal.survivors visible eq,le,lt⟩
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr freshHit)
  exact (Finset.card_le_card part).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (List.toFinset_card_le _) _))

def Standing (I : Inputs) (d : Bool) (p : Point) (o : Spot) :=
  Parked o ∨ ∃u,o=.vertex u ∧ Open I d p u

theorem idle (ready : Ready a I dir l r A B es)
    (old : Law I f) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (path : Anchor.Receipt I d p L f F j skipped)
    {o : Spot} (standing : Standing I d p o) :
    Anchor.potential target_ F (!d) o≤Anchor.potential I f (!d) o+150+1240*L.length := by
  rcases standing with parked|⟨u,rfl,h⟩
  · have cost := Anchor.idle (p:=p) (L:=L) (I:=I) (d:=d) (f:=f) (F:=F) parked
    omega
  have rank_ := marked (f:=f) (F:=F) (u:=u) ready.legal legal
    (fun _ => hold ready old legal away dis path h)
  have zone := available legal away dis h
  have length_ := (other_cost (I:=I) (d:=d) (p:=p) (L:=L) (b:=u)).1
  simp only [Anchor.potential,Anchor.saved,reduceCtorEq,↓reduceIte,Swing.Both.potential,Glide.credit,
    Bool.not_not] at length_ ⊢
  omega

end Zig.Dual

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
