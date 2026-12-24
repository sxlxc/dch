module

public import DCH.Merger.Machine.ScanPivotNativePhaseShield
import Mathlib.Tactic

/-! An opposite cached contact is a predecessor of a visible guard with an adjacent guard from the same source. -/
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

namespace Zig.Phase
open March Memo Trim Region Glide Turn
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

def Watch (I : Inputs) (d : Bool) (u : Point) :=
  Guard I d u ∧ ∃a∈I.side d,Adjacent (upperVertices I.points) a u

def Stable (I : Inputs) (d : Bool) (f F : Mate) :=
  ∀u,Watch I (!d) u → ∀x∈prior f u,x∉I.visible → F u=f u

theorem watched (ok : I.Legal) (g : Guard I d u)
    (m : Hidden I d z) (band : Band I d u z)
    (own : x∈I.side (!d)) (cap : Ceiling (I.side (!d)) u (some x))
    (lt : z.1<x.1) : Watch I d u := by
  obtain ⟨left,right,cut⟩ := List.append_of_mem g.1.2
  by_contra no
  apply first ok cut _ m band own cap lt
  intro a ha
  have adj := (prev_iff cut).mp ha
  exact (Swing.side_or (mem_upperChain.mpr adj.1)).resolve_left (fun h => no ⟨g,a,h,adj⟩)

theorem rank_lt (m : z∈P) (lt : z.1<x.1) : prefixLen P z<prefixLen P x := by
  induction P with
  | nil => contradiction
  | cons u P ih =>
    rcases List.mem_cons.mp m with rfl|rest
    · simpa [prefixLen,lt] using
        Nat.lt_succ_of_le (prefix_mono (P:=P) lt.le)
    · have bound := ih rest
      by_cases lo : u.1<z.1
      · simpa [prefixLen,lo,lo.trans lt] using bound
      by_cases high : u.1<x.1
      · simpa [prefixLen,lo,high] using Nat.lt_succ_of_lt bound
      simpa [prefixLen,lo,high] using bound


namespace Change

variable (e : Change I d p L left right)
include e

theorem marked (protect : Shield target_ d fresh_ right) (law : Law I f) (stay : Stable I d f F)
    (prev : Hidden I (!d) z) (now : Hidden target_ (!d) z)
    (mark : Marked I (!d) f z) : Marked target_ (!d) F z := by
  obtain ⟨u,h,near,lt⟩ := mark
  unfold rank at lt
  cases eq : prior f u with
  | none => simp [eq] at lt
  | some x =>
    have less : prefixLen (I.side (!(!d))) z<prefixLen (I.side (!(!d))) x := by simpa [eq] using lt
    have low : z.1<x.1 := lt_of_not_ge (fun ge => less.not_ge (prefix_mono ge))
    obtain ⟨own,cap⟩ := held e.off law h.1.1 eq
    have hidden := not_public near (by simpa using own) low cap.1
    have watch := watched e.ok h prev near own cap low
    have same := stay u watch x eq hidden
    have hit : prior F u=some x := by simpa only [prior,same] using eq
    exact ⟨u,e.guard protect h,e.same h.1 prev now near,
      by simpa [rank,hit] using rank_lt now.1 low⟩

theorem inner_bound (protect : Shield target_ d fresh_ right) (law : Law I f)
    (stay : Stable I d f F) :
    (inner target_ (!d) F).card≤(inner I (!d) f).card+L.length := by
  have sub : inner target_ (!d) F⊆inner I (!d) f∪L.toFinset := by
    intro z hz
    by_cases fresh : z∈L
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr fresh)
    obtain ⟨m,n⟩ := mem_released.mp hz
    have prev := e.old_hidden m fresh
    exact Finset.mem_union_left _ (mem_released.mpr ⟨prev,fun mark =>
      n (e.marked protect law stay prev m mark)⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (List.toFinset_card_le _) _))

theorem cost (protect : Shield target_ d fresh_ right) (law : Law I f)
    (stay : Stable I d f F) :
    potential target_ (!d) F≤potential I (!d) f+650*L.length := by
  have a := e.outer_bound
  have b := e.inner_bound protect law stay
  unfold potential
  omega

end Change

end Zig.Phase

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
