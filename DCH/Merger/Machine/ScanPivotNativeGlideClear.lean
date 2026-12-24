module

public import DCH.Merger.Machine.ScanPivotNativeGlideTail
import Mathlib.Tactic

/-! In a homogeneous old run, deleting p can only report opposite vertices. No guard or output hypothesis is needed for this case. -/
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

namespace Zig.Glide
open March Memo
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}

def Clear (I : Inputs) (d : Bool) (p y : Point) :=
  y∈I.side d ∧ ∃left right,I.visible=left++p::y::right ∧ ∀q∈left.getLast?,q∈I.side d

theorem source_report (ok : I.Legal) (legal : LegalReplace I d p L)
    (h : Clear I d p y) (visible : x∈fresh_) :
    x∈L ∨ x∈I.side (!d) := by
  by_cases gone : p∈L
  · have same := Solo.retain_one ok legal gone
    have id_ (xs : List Point) : splice p [p] xs=xs := by
      induction xs with
      | nil => rfl
      | cons z zs ih => by_cases m : z=p <;> simp [splice,m,ih]
    have eq : target_=I := by cases d <;> simp [Inputs.replace,same,id_,Inputs.write,Inputs.side]
    rw [eq] at visible
    obtain ⟨seen,notseen⟩ := List.mem_filter.mp visible
    exact False.elim (of_decide_eq_true notseen seen)
  obtain ⟨own,left,right,cut,homogeneous⟩ := h
  have vy := (advance_guard cut (show y∈(y::right).head? from rfl)).1
  obtain ⟨U,V,part⟩ := Tie.split ok legal gone
  have neq : y≠p := fun eq => (advance_guard cut (show y∈(y::right).head? from rfl)).2.ne'
    (congrArg Prod.fst eq)
  by_cases same : x∈(target_).side d
  · have near := Trim.slab_visible ok legal part visible same
    have fresh := of_decide_eq_true (List.mem_filter.mp visible).2
    rw [Trim.slab,own_prev ok legal part cut homogeneous,
      Trim.right_neighbor ok legal part cut (keep_side own neq)] at near
    rcases List.mem_append.mp near with h|h
    · rcases List.mem_append.mp h with prior|now
      · exact False.elim (fresh (cut ▸ List.mem_append_left _
          (List.mem_of_mem_getLast? (Option.mem_toList.mp prior))))
      · exact .inl now
    · have eq : y=x := Option.some.inj (Option.mem_toList.mp h)
      exact False.elim (fresh (eq ▸ vy))
  · have inside := upperVertices_subset _ (mem_upperChain.mp (List.mem_filter.mp visible).1)
    rw [←side_union _ d,Solo.other_after] at inside
    exact .inr (List.mem_toFinset.mp ((Finset.mem_union.mp inside).resolve_left
      (fun m => same (List.mem_toFinset.mp m))))

theorem Clear.tail (h : Clear I d p y) (ok : I.Legal) (legal : LegalReplace I d p [])
    :
    Tail I d p [] y := by
  have next_ : Next I d p y := by
    obtain ⟨own,left,right,cut,_⟩ := h
    exact ⟨own,left,right,cut⟩
  exact ⟨next_,.inr (fun x hx =>
    (source_report ok legal h (List.mem_of_mem_getLast? hx)).resolve_left (by simp))⟩

def Eligible (I : Inputs) (d : Bool) (p : Point) (L : List Point) (y : Point) :=
  Window I d p L y ∨ Tail I d p L y

theorem Receipt.complete (path : Receipt I d p L f F j skipped)
    (ready : Ready a I dir l r A B es) (law : Law I f) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_) (h : Eligible I d p L y) (pos : x=p ∨ x=y) :
    150*j+320*skipped.length+potential target_ F d y≤potential I f d x+320 := by
  rcases h with window|tail_
  · exact path.paid ready law legal away dis window pos
  by_cases keep : p∈L
  · have fee := (path.warm ready law legal away dis tail_.1 pos).1
    obtain ⟨_,_,_,_,_,plan⟩ := path
    obtain rfl := (plan.resolve_right (fun h => h.1 keep)).2.2
    obtain ⟨⟨_,_,right,cut⟩,_⟩ := tail_
    have py := (advance_guard cut (show y∈(y::right).head? from rfl)).2
    have le : x.1≤y.1 := by rcases pos with rfl|rfl <;> simp [py.le]
    have cap := Finset.card_le_card (new_subset legal away le)
    unfold potential
    rw [List.length_nil];omega
  · exact path.paid ready law legal away dis
      (tail_.window legal keep (absent ready legal keep away)) pos

end Zig.Glide

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
