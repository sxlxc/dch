module

public import DCH.Merger.Machine.ScanPivotNativeSwingNeighbors
import Mathlib.Tactic

/-! Every deletion with a same-source right guard, and all mixed or screened insertions, retire the traversed sibling interval. -/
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

def Eligible (I : Inputs) (d : Bool) (p : Point) (L : List Point) (y : Point) :=
  y∈I.side d ∧ ∃left right,I.visible=left++p::y::right ∧
    (L=[] ∨ Control (I.replace d p L) d left y ∨ Glide.Eligible I d p L y)

theorem control (h : Eligible I d p L y)
    (ok : I.Legal) (legal : LegalReplace I d p L) (dis : exclusive target_) (gone : p∉L)
    (missing : p∉(target_).points) (cut : I.visible=left++p::y::right) : Control target_ d left y := by
  obtain ⟨own,P,Q,eq,rule⟩ := h
  obtain ⟨rfl,_⟩ := Glide.same_position cut eq
  rcases rule with rfl|good|old
  · exact pure_control ok legal dis missing cut own
  · exact good
  · have window : Glide.Window I d p L y :=
      old.elim id (fun tail_ => tail_.window legal gone missing)
    rcases window.2 with ⟨_,U,V,other,covered⟩|bridge
    · obtain ⟨rfl,_⟩ := Glide.same_position cut other
      exact Or.inl (by rw [Solo.other_after];exact covered)
    · exact Or.inr (Or.inl bridge)

theorem Receipt.warm (path : Receipt I d p L f F j skipped)
    (ready : Ready a I dir l r A B es) (legal : LegalReplace I d p L) (law : Law I f)
    (away : p∉I.side (!d)) (dis : exclusive target_) (h : Eligible I d p L y)
    (on : Memo.Active f y) (pos : x=p ∨ x=y) :
    F y=f y ∧
    j+(Glide.FreshZone target_ d y).card≤(Glide.FreshZone I d x).card+1 ∧
    skipped.length+(Glide.FreshZone target_ d y).card≤(Glide.FreshZone I d x).card+1 := by
  have own := h.1
  obtain ⟨left,right,cut,_⟩ := h.2
  have py := (Glide.advance_guard cut (show y∈(y::right).head? from rfl)).2
  have le : x.1≤y.1 := by rcases pos with rfl|rfl <;> simp [py.le]
  rcases path with ⟨_,rfl,rfl,rfl⟩|⟨gone,U,V,P,Q,piece,where_,plan⟩
  · have card := Finset.card_le_card (Glide.new_subset legal away le)
    rw [List.length_nil]
    exact ⟨rfl,by omega,by omega⟩
  obtain ⟨rfl,rfl⟩ := Glide.same_position cut where_
  have stay : y≠p := fun eq => py.ne' (congrArg Prod.fst eq)
  have warm := active_after ready.legal legal gone law dis away own stay on
  have rule := control h ready.legal legal dis gone (absent ready legal gone away) cut
  obtain ⟨rfl,W,trace,rfl⟩ := plan.traced (Trim.split_after piece) warm (keep_side own stay)
  refine ⟨?_,trace.charge legal away cut pos rule⟩
  obtain ⟨z,pair,_⟩ := warm
  unfold spliced detach at pair ⊢
  split at pair <;> try contradiction
  split at pair <;> try contradiction
  simp_all only [↓reduceIte]

namespace Both

def potential (I : Inputs) (f : Mate) (d : Bool) (x : Point) :=
  Glide.credit I f d x + 470*(Glide.FreshZone I d x).card

theorem potential_cap : potential I f d x≤620*(I.side (!d)).length := by
  have cardinal : (Glide.FreshZone I d x).card≤(I.side (!d)).length :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (List.toFinset_card_le _)
  unfold potential Glide.credit
  omega

theorem Receipt.paid (path : Receipt I d p L f F j skipped)
    (ready : Ready a I dir l r A B es) (law : Law I f) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_) (h : Eligible I d p L y) (pos : x=p ∨ x=y) :
    150*j+320*skipped.length+potential target_ F d y≤potential I f d x+470 := by
  obtain ⟨left,right,M,j₁,j₂,cut,move,plan,rfl⟩ := path
  have own := h.1
  obtain ⟨P,Q,where_,_⟩ := h.2
  obtain ⟨rfl,rfl⟩ := Glide.same_position where_ cut
  obtain ⟨mid,_,guard⟩ :=
    move.sweep law ready.legal legal.present (Glide.was_exclusive away dis) cut
  obtain ⟨on,starting,ending⟩ := guard y rfl own
  obtain ⟨eq,up,down⟩ := plan.warm ready legal mid away dis h on pos
  have same : (target_).side (!d)=I.side (!d) := Solo.other_after I d p L
  have cost : Glide.rank F y ((target_).side (!d))=Glide.rank M y (I.side (!d)) := by
    simp only [Glide.rank,Glide.prior,eq,same]
  unfold potential Glide.credit
  rw [cost,same]
  have le : Glide.rank M y (I.side (!d))≤(I.side (!d)).length := Glide.rank_le
  rcases pos with rfl|rfl <;> omega

theorem Receipt.bound (path : Receipt I d p L f F j skipped) (ok : I.Legal)
    (law : Law I f) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_) :
    j≤2*(I.side (!d)).length ∧ skipped.Nodup ∧ skipped⊆I.side (!d) ∧ ∀x∈skipped,x∉fresh_ := by
  obtain ⟨left,right,M,j₁,j₂,cut,move,plan,rfl⟩ := path
  have a := (move.sweep law ok legal.present (Glide.was_exclusive away dis) cut).2.1
  have b := plan.probes
  exact ⟨by omega,plan.bound⟩

end Both

end Zig.Swing

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
