module

public import DCH.Merger.Machine.ScanPivotNativeFenceLoss
import Mathlib.Tactic

/-! Transfers of both reserves on the edited side. A contact at the first source to the right cannot point back into its own band when it is retired. -/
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

namespace Zig.Fence
open March Memo Trim Region Glide Turn Phase Bypass
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

theorem carry {P Q : Point → Prop} (_legal : LegalReplace I d p L)
    (_away : p∉I.side (!d)) (sub : released target_ d Q⊆released I d P)
    (m : Hidden target_ d z) (old : P z) : Q z := by
  by_contra no
  exact (mem_released.mp (sub (mem_released.mpr ⟨m,no⟩))).2 old

theorem middle_sub (ok : I.Legal) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (safe : Safe I d p L)
    (outer_ : Phase.outer target_ d⊆Phase.outer I d)
    (inner_ : Phase.inner target_ d F⊆Phase.inner I d f)
    (next : ∀z,Hidden target_ d z → First I d z p → Inside I d z → Visible target_ d z) :
    middle target_ d F⊆middle I d f := by
  intro z hz
  obtain ⟨m,n⟩ := mem_released.mp hz
  refine mem_released.mpr ⟨m.before legal away,?_⟩
  rintro (mark|⟨inside,u,h⟩)
  · exact n (Or.inl (carry legal away inner_ m mark))
  · apply n
    refine Or.inr ⟨carry legal away outer_ m inside,?_⟩
    by_cases ne : u=p
    · exact next _ m (ne ▸ h) inside
    · exact ⟨_,h.after ok legal safe m inside ne⟩

theorem follows (ok : I.Legal)
    (old : Law I f) (off : exclusive I) (cut : I.visible=left++p::right)
    (low : ∀a∈left.getLast?,a∈I.side (!d)) (m : Hidden I d z) (h : Public I d u)
    (near : Band I d u z) (lt : prefixLen (I.side (!d)) z<rank f u (I.side (!d))) :
    u≠p := by
  intro eq
  subst u
  obtain ⟨x,hit,lt⟩ := target_prior lt
  obtain ⟨own,cap⟩ := held off old h.1 hit
  exact Phase.first ok cut low m near own cap lt

theorem late_splice (ok : I.Legal) (old : Law I f)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (off : exclusive I) (dis : exclusive target_) (safe : Safe I d p L)
    (cut : I.visible=left++p::right)
    (low : ∀a∈left.getLast?,a∈I.side (!d))
    (fixed : ∀z,Hidden I d z → Inside I d z → ∀u,Band I d u z → Band target_ d u z) :
    late target_ d (spliced f p L)⊆late I d f := by
  intro z hz
  obtain ⟨m,n⟩ := mem_released.mp hz
  have prev := m.before legal away
  refine mem_released.mpr ⟨prev,?_⟩
  intro mark
  have inside := (mark.known old off).1
  obtain ⟨u,h,near,lt⟩ := mark
  obtain ⟨x,eq,_⟩ := target_prior lt
  have ne := follows ok old off cut low prev h.1 near lt
  have own := (held off old h.1.1 eq).1
  have link : f u=some x := (asc eq).1
  have stay := detach_keeps old (upperVertices_subset _ (mem_upperChain.mp legal.exposed)) link
    ne (fun id => away (id ▸ own))
  have q := fresh ok legal safe.1 dis (upperVertices_subset _ (mem_upperChain.mp h.1.2))
  have same : spliced f p L u=f u := by simp [spliced,q,stay,link]
  exact n ⟨u,h.after ok legal safe m inside ne,fixed z prev inside _ near,
    by rw [Solo.other_after];simpa only [rank,prior,same] using lt⟩

theorem First.band (h : First I d z u) (m : Inside I d z) : Band I d u z := by
  obtain ⟨v,x,vis,near,_,cap,lt⟩ := m
  exact (near.symm.middle h.2.1.le (h.2.2 v vis.1 (lt.trans cap.1))).symm

theorem next (ok : I.Legal) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (safe : Safe I d p L) (w : Region.Window I d left right p y)
    (now : Hidden target_ d z) (h : First I d z p) (m : Inside I d z) : Visible target_ d z := by
  exact ⟨y,Visible.next ⟨_,h⟩ ok legal safe now m w away (h.band m) (h.2.1.trans w.prev.2.2.1)⟩

end Zig.Fence

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
