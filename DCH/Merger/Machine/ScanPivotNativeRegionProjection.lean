module

public import DCH.Merger.Machine.ScanPivotNativeRegionBand
import Mathlib.Tactic

/-! Project the unique newly exposed vertex of the edited source to the old pivot. The projection is strictly increasing on that source. -/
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

namespace Zig.Region
open March Memo Glide
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}

variable {b u v : Point}

def Single (I : Inputs) (d : Bool) (p : Point) (L : List Point) :=
  ∀u∈I.report (I.replace d p L), u∈(I.replace d p L).side d →
  ∀v∈I.report (I.replace d p L), v∈(I.replace d p L).side d → u=v

structure Edit (I : Inputs) (d : Bool) (p : Point) (L left right : List Point) (y : Point) : Prop
    extends Window I d left right p y where
  ok : I.Legal
  legal : LegalReplace I d p L
  gone : p∉L
  missing : p∉(I.replace d p L).points
  away : p∉I.side (!d)
  dis : exclusive (I.replace d p L)
  single : Single I d p L

def origin (I : Inputs) (p x : Point) := if x∈I.visible then x else p

namespace Edit

variable (e : Edit I d p L left right y)
include e

theorem prev_dis : exclusive I := was_exclusive e.away e.dis

theorem after : (target_).visible=left++fresh_++y::right :=
  JoinDelete.chain_splice e.missing e.legal.union_shrinks
    (fun _ h ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp h)) ne) e.cut

theorem before_p : Public I d p := ⟨e.legal.present,e.legal.exposed⟩

theorem before_y : Public I d y := ⟨e.high,mem_upperChain.mpr e.prev.2.1⟩

theorem high_y : Public target_ d y := by
  have ne : y≠p := fun eq => e.prev.2.2.1.ne' (congrArg Prod.fst eq)
  exact ⟨keep_side e.high ne,e.legal.survivors e.before_y.2 ne⟩

theorem from_old (vis : Public target_ d u) : Public I d (origin I p u) := by
  unfold origin
  split
  · rename_i seen
    exact ⟨Tie.existed e.legal seen vis.1,seen⟩
  · exact e.before_p

theorem separates (a : x∈left) (b : u∈fresh_) : x.1<u.1 ∧ x.1<p.1 := by
  have ord := upperChain_increasing (target_).points
  change List.Pairwise _ (target_).visible at ord
  rw [e.after] at ord
  have old := upperChain_increasing I.points
  change List.Pairwise _ I.visible at old
  rw [e.cut] at old
  exact ⟨(List.pairwise_append.mp (List.pairwise_append.mp ord).1).2.2 _ a _ b,
    (List.pairwise_append.mp old).2.2 _ a _ List.mem_cons_self⟩

theorem upper (a : x∈y::right) (b : u∈fresh_) : u.1<x.1 ∧ p.1<x.1 := by
  have ord := upperChain_increasing (target_).points
  change List.Pairwise _ (target_).visible at ord
  rw [e.after] at ord
  have old := upperChain_increasing I.points
  change List.Pairwise _ I.visible at old
  rw [e.cut] at old
  exact ⟨(List.pairwise_append.mp ord).2.2 _ (List.mem_append_right _ b) _ a,
    (List.pairwise_cons.mp (List.pairwise_append.mp old).2.1).1 _ a⟩

theorem band_origin (vis : u∈(target_).visible) : Band I d u (origin I p u) := by
  unfold origin
  split
  · exact Band.refl _
  rename_i fresh
  have new_ : u∈fresh_ := List.mem_filter.mpr ⟨vis,decide_eq_true fresh⟩
  intro a wall
  have mem := wall.2
  rw [e.cut] at mem
  rcases List.mem_append.mp mem with old|rest
  · have h := e.separates old new_
    exact iff_of_true h.1 h.2
  rcases List.mem_cons.mp rest with rfl|later
  · exact False.elim (e.away wall.1)
  have h := e.upper later new_
  exact iff_of_false h.1.not_gt h.2.not_gt

theorem increasing (a : Public target_ d u) (b : Public target_ d v) (lt : u.1<v.1) :
    (origin I p u).1 < (origin I p v).1 := by
  have split_ (x) (seen : Public target_ d x) (prior : x∈I.visible) : x∈left ∨ x∈y::right := by
    rw [e.cut] at prior
    refine (List.mem_append.mp prior).imp_right (fun h => (List.mem_cons.mp h).resolve_left ?_)
    rintro rfl
    exact e.missing (upperVertices_subset _ (mem_upperChain.mp seen.2))
  unfold origin
  split_ifs with m n n
  · exact lt
  · have fresh : v∈fresh_ := List.mem_filter.mpr ⟨b.2,decide_eq_true n⟩
    rcases split_ _ a m with low|high
    · exact (e.separates low fresh).2
    · exact (lt.asymm (e.upper high fresh).1).elim
  · have fresh : u∈fresh_ := List.mem_filter.mpr ⟨a.2,decide_eq_true m⟩
    rcases split_ _ b n with low|high
    · exact (lt.asymm (e.separates low fresh).1).elim
    · exact (e.upper high fresh).2
  · have eq := e.single u (List.mem_filter.mpr ⟨a.2,decide_eq_true m⟩) a.1
      v (List.mem_filter.mpr ⟨b.2,decide_eq_true n⟩) b.1
    exact False.elim (lt.ne (congrArg Prod.fst eq))

end Edit

end Zig.Region

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
