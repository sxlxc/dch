module

public import DCH.Merger.Machine.ScanPivotNativeRimDeleteTotal
import Mathlib.Tactic

/-! A local certificate for skipping the opposing walk. Any surviving supporting ray reaching behind the interval protects every edited vertex in it. -/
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

namespace Zig.Shield
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

def Behind (edge : Option Point) (x : Point) := ∃b∈edge,x.1≤b.1

def Outside (H : List Point) (edge : Option Point) (y : Point) :=
  (∀z∈H.head?, y.1≤z.1) ∨ (∃x∈H.getLast?,Behind edge x)

def Screen (edge : Option Point) (u x : Point) := ∃b∈edge,¬Scan.strictTurn b x u

def Spans (edge : Option Point) (y u x : Point) :=
  y.1≤u.1 ∧ (x=u ∨ Screen edge u x)

def Across (wallet : Wallet) (d : Bool) (edge : Option Point) (y : Point) :=
  ∃u x,wallet d=some (u,x) ∧ Spans edge y u x

def ReadyRay (f : Mate) (edge : Option Point) (y : Point) :=
  ∃x∈f y,x.1≤y.1 ∧ (x=y ∨ Screen edge y x)

def Enable (I : Inputs) (d : Bool) (left right : List Point) (f : Mate) (wallet : Wallet) :=
  ∃y∈right.head?,y∈I.side d ∧ (Outside (I.side (!d)) left.getLast? y ∨
    Across wallet d left.getLast? y ∨ ReadyRay f left.getLast? y)

def Test (I : Inputs) (d : Bool) (p : Point) (f : Mate) (wallet : Wallet) :=
  ∃left right,I.visible=left++p::right ∧ Enable I d left right f wallet

theorem Outside.exclude (h : Outside (I.side (!d)) edge y) (ok : I.Legal)
    (hz : z∈I.side (!d)) (low : Live edge z) (high : z.1<y.1) : False := by
  have inc := (BaseChain.of_canonical (ok.side_canonical (!d))).increasing
  rcases h with first|⟨x,last,b,at_,le⟩
  · generalize I.side (!d)=H at first hz inc
    cases H with
    | nil => contradiction
    | cons x xs =>
      have le := first x rfl
      rcases List.mem_cons.mp hz with rfl|h
      · exact high.not_ge le
      · exact high.not_ge (le.trans ((List.pairwise_cons.mp inc).1 _ h).le)
  · obtain ⟨q,hq,small⟩ := Trim.last_ge hz inc
    obtain rfl := Option.some.inj (hq.symm.trans last)
    exact (low b at_).not_ge (small.trans le)

theorem Spans.exclude (pass : Spans edge y u x) (off : exclusive I) (legal : LegalReplace I d p L)
    (earlier : p.1<y.1) (high : Public I d u) (ray : Directed I x u)
    (vis : z∈(target_).visible) (own : z∈(target_).side (!d)) (low : Live edge z)
    (lt : z.1<y.1) (seen : ∀b∈edge,b∈(target_).visible) : False := by
  have ne : u≠p := fun eq => (earlier.trans_le pass.1).ne' (congrArg Prod.fst eq)
  have latest := legal.survivors high.2 ne
  obtain ⟨g,hg,cap⟩ := ray
  have side : g=(!d) := by rw [←unique_owner off hg high.1];simp
  subst g
  rcases cap with ⟨rfl,no⟩|⟨here,best⟩
  · exact (lt.trans_le pass.1).not_ge ((no.keep legal) _ (subset_upperClosure _ (List.mem_toFinset.mpr own)))
  have held : x≠p := Ne.symm (distinct off legal.present here)
  have le := (best.keep legal).excludes (keep_side here held) vis own latest (lt.trans_le pass.1)
  obtain ⟨b,at_,blocked⟩ := pass.2.resolve_left (fun eq => best.1.ne (congrArg Prod.fst eq))
  have a := low _ at_
  have l := lt.trans_le pass.1
  have step := upperVertex_slopes (mem_upperChain.mp vis)
    (upperVertices_subset _ (mem_upperChain.mp (seen _ at_)))
    (upperVertices_subset _ (mem_upperChain.mp latest)) a l
  have abs : dual u (edgeSlope z u)<dual b (edgeSlope z u) := by
    rw [←dual_eq_slope l,dual_lt_left a]
    exact step
  have ac := a.trans_le le
  have au := ac.trans best.1
  have val := (dual_le_left l _).mp ((best.keep legal).2 _ (subset_upperClosure _ (List.mem_toFinset.mpr own)))
  have goal := val.trans_lt ((dual_lt_left au _).mp abs)
  have test := (dual_lt_left au _).mpr goal
  rw [←dual_eq_slope best.1,dual_lt_left ac] at test
  exact blocked ((div_lt_div_iff₀ (sub_pos.mpr best.1) (sub_pos.mpr ac)).mp test)

theorem Test.window (test : Test I d p f wallet) (ok : I.Legal) (off : exclusive I)
    (law : Law I f) (valid : Relay.Valid I wallet) (legal : LegalReplace I d p L) (dis : exclusive target_) :
    ∃left y right,I.visible=left++p::y::right ∧ y∈I.side d ∧
      ((target_).visible=left++fresh_++y::right → ∃Q,Slice target_ left fresh_ right (!d) [] Q y) := by
  obtain ⟨left,R,cut,y,pos,side,check⟩ := test
  obtain ⟨right,rfl⟩ := List.head?_eq_some_iff.mp pos
  have ⟨vis,lt⟩ := advance_guard cut (show y∈(y::right).head? from rfl)
  have stay := keep_side (d:=d) (L:=L) side (fun eq : y=p => lt.ne' (congrArg Prod.fst eq))
  obtain ⟨Q,tail,part⟩ := List.append_of_mem stay
  refine ⟨left,y,right,cut,side,fun now => ⟨Q,legal.result,dis,now,⟨tail,by simpa using part⟩,
    ⟨_,rfl⟩,?_⟩⟩
  intro z hz own
  have site : Slice target_ left fresh_ right (!d) ((target_).side (!d)) Q y :=
    ⟨legal.result,dis,now,⟨tail,by simpa using part⟩,⟨[],by simp⟩,fun _ _ h => h⟩
  have low := site.toward hz
  have hi := Memo.below now hz
  have here : z∈(target_).visible := (List.mem_filter.mp hz).1
  exfalso
  rcases check with outside|⟨u,x,hit,pass⟩|⟨x,hit,bound,behind⟩
  · exact outside.exclude ok (by rw [Solo.other_after] at own;exact own) low hi
  · have guard_ := valid _ _ _ hit
    exact pass.exclude off legal lt guard_.1 guard_.2.1 here own low hi (fun _ h => site.bound h)
  have ray := law.cap _ (upperVertices_subset _ (mem_upperChain.mp vis)) _ hit bound
  exact Spans.exclude ⟨le_rfl,behind⟩ off legal lt ⟨side,vis⟩ ray here own low hi (fun _ h => site.bound h)

end Zig.Shield

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
