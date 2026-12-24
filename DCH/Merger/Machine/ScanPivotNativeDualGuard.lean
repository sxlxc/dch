module

public import DCH.Merger.Machine.ScanPivotNativeAnchorAccounting
public import DCH.Merger.Machine.ScanPivotNativeRegionRetention
import Mathlib.Tactic

/-! A point followed by a same-source visible neighbor cannot be the opposed contact of any visible guard. This protects the two simultaneous scans without a parked-side assumption. -/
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

def Protected (I : Inputs) (d : Bool) (p : Point) :=
  p∈I.side d ∧ ∃y∈I.side d,Adjacent (upperVertices I.points) p y

theorem Protected.visible (m : Protected I d p) : p∈I.visible :=
  mem_upperChain.mpr m.2.choose_spec.2.1

theorem Protected.excludes (m : Protected I d p) (off : exclusive I)
    (own : u∈I.side (!d)) (vis : u∈I.visible) (hit : Ceiling (I.side d) u (some p)) :
    False := by
  obtain ⟨y,side,adj⟩ := m.2
  have le := adj.2.2.2 _ (mem_upperChain.mp vis) hit.1
  have lt := le.lt_of_ne (fun eq =>
    distinct off side own (upperVertex_x_injective adj.2.1 (mem_upperChain.mp vis) eq))
  have bound := hit.excludes m.1 (mem_upperChain.mpr adj.2.1) side vis lt
  exact adj.2.2.1.not_ge bound

theorem Protected.off (m : Protected I d p) (off : exclusive I) (old : Law I f)
    (own : u∈I.side (!d)) (vis : u∈I.visible) (hit : x∈prior f u) : x≠p := by
  intro eq
  subst x
  have cap := (held off old own hit).2
  rw [Bool.not_not] at cap
  exact m.excludes off own vis cap

theorem prev (cut : I.visible=left++p::y::right) (hp : p∈I.side d) (hy : y∈I.side d) :
    Protected I d p :=
  ⟨hp,y,hy,(prev_iff (show I.visible=(left++[p])++y::right by simpa using cut)).mp (by simp)⟩

theorem rank_enroll (left_ : Protected I (!d) u) (right_ : Protected I d y)
    (off : exclusive I) (old : Law I f) (after : Law I (enroll f q y))
    (hit : enroll f q y y=some q) (low : q.1≤y.1) (seen : x∈prior f u) :
    enroll f q y u=f u := by
  have hy := upperVertices_subset _ (mem_upperChain.mp right_.visible)
  have yh := (after.close _ hy _ hit).1
  have opp : x∈I.side d := by simpa using (held off old left_.1 seen).1
  have uy := Ne.symm (distinct off right_.1 left_.1)
  have xy := right_.off off old left_.1 left_.visible seen
  have pair : u≠q ∧ x≠q := by
    obtain ⟨g,side,self|contact⟩ := after.cap _ hy _ hit low
    · rw [self.1];exact ⟨uy,xy⟩
    · have eq : g=(!d) := by rw [←unique_owner off side right_.1];simp
      subst g
      exact ⟨fun id => left_.excludes off (by simpa using right_.1) right_.visible (id ▸ contact.2),
        distinct off opp contact.1⟩
  have link : f u=some x := (asc seen).1
  have u₁ := detach_keeps old yh link pair.1 pair.2
  have u₂ := detach_keeps (old.detach yh) hy u₁ uy xy
  simp [enroll,pair.1,uy,u₂,link]

end Zig.Dual

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
