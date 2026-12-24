module

public import DCH.Merger.Machine.ScanPivotNativeBypassPass
import Mathlib.Tactic

/-! Preservation on a chord replacement needs no restriction on packet length or on the number of exposed vertices in that packet. -/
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

namespace Zig.Bypass
open March Memo Trim Region Glide Turn Phase
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

namespace Pass

variable (e : Pass I d p L left right y b)
include e

theorem far (m : Public target_ d v) (same : Band target_ d v u)
    (away : ¬Band I d p u) : Public I d v := by
  have old : v∈I.visible := by
    by_contra no
    have fresh : v∈fresh_ := List.mem_filter.mpr ⟨m.2,decide_eq_true no⟩
    apply away
    apply Band.trans _ (same.was e.legal e.away)
    intro z wall
    exact (not_iff_not.mp (by
      have zold : z∈I.visible := wall.2
      have znew := (wall.keep e.legal e.away).2
      have pv : p∈I.visible := e.legal.exposed
      have hz : z∈I.side (!d) := wall.1
      have oldne : z.1≠p.1 := fun eq => e.away ((upperVertex_x_injective
        (mem_upperChain.mp zold) (mem_upperChain.mp pv) eq) ▸ hz)
      have newne : z.1≠v.1 := fun eq => distinct e.dis m.1 (wall.keep e.legal e.away).1
        (upperVertex_x_injective (mem_upperChain.mp m.2) (mem_upperChain.mp znew) eq.symm)
      rw [not_lt,not_lt,le_iff_lt_or_eq,le_iff_lt_or_eq,or_iff_left oldne.symm,or_iff_left newne.symm]
      exact (e.public_order ⟨wall.1,wall.2⟩ fresh).symm))
  exact ⟨Tie.existed e.legal old m.1,old⟩

theorem guard (h : Guard I d u) (away : ¬Band I d p u) : Guard target_ d u := by
  have ne : u≠p := fun eq => away (eq ▸ Band.refl _)
  refine ⟨⟨keep_side h.1.1 ne,e.legal.survivors h.1.2 ne⟩,?_⟩
  rintro ⟨a,c,ma,mc,ac,cu,ga,gc⟩
  exact h.2 ⟨_,_,e.far ma ga away,e.far mc gc away,ac,cu,ga.was e.legal e.away,gc.was e.legal e.away⟩

theorem inner_sub (old : Law I f) : Phase.inner target_ d (spliced f p L)⊆Phase.inner I d f := by
  intro z hz
  obtain ⟨m,n⟩ := mem_released.mp hz
  have prev := m.before e.legal e.away
  refine mem_released.mpr ⟨prev,?_⟩
  rintro ⟨u,h,near,lt⟩
  unfold rank at lt
  cases eq : prior f u with
  | none => simp [eq] at lt
  | some x =>
    have less : prefixLen (I.side (!d)) z<prefixLen (I.side (!d)) x := by simpa [eq] using lt
    have low : z.1<x.1 := lt_of_not_ge (fun ge => less.not_ge (prefix_mono ge))
    obtain ⟨own,cap⟩ := held e.off old h.1.1 eq
    have away := e.unmarked prev h near own cap low
    have ne : u≠p := fun eq => away (eq ▸ Band.refl _)
    have link : f u=some x := (asc (show x∈prior f u from eq)).1
    have stay := detach_keeps old (upperVertices_subset _ (mem_upperChain.mp e.legal.exposed)) link
      ne (fun id => e.away (id ▸ own))
    have off := fresh e.ok e.legal e.gone e.dis (upperVertices_subset _ (mem_upperChain.mp h.1.2))
    have kept : spliced f p L u=f u := by simp [spliced,off,stay,link]
    exact n ⟨u,e.guard h away,e.band near,by rw [Solo.other_after];simpa only [rank,prior,kept] using lt⟩

theorem cost (old : Law I f) :
    joint target_ (kept f p L)≤joint I f+650*L.length := by
  have outer_ := Finset.card_le_card e.outer_sub
  have inner_ := Finset.card_le_card (e.inner_sub old)
  have ne : y≠p := fun eq => e.window.prev.2.2.1.ne' (congrArg Prod.fst eq)
  have idle := e.toChange.cost (Or.inl ⟨y,rfl,keep_side e.high ne⟩) old (e.splice_stable old)
  rw [joint_at (d:=d),joint_at (I:=I) (d:=d),kept,ite_eq_right e.gone]
  unfold Phase.potential at idle ⊢
  omega

end Pass

end Zig.Bypass

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
