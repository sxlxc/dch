module

public import DCH.Merger.Machine.ScanPivotNativeRegionProjection
import Mathlib.Tactic

/-! Only intervals with at least two edited vertices can trigger a guard sweep. They can shrink or split as new sibling vertices become visible. -/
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

def Needed (I : Inputs) (d : Bool) (z : Point) :=
  z∈I.side (!d) ∧ z∉I.visible ∧ ∃u v,Public I d u ∧ Public I d v ∧
    u.1<v.1 ∧ Band I d u z ∧ Band I d v z

def Guard (I : Inputs) (d : Bool) (u : Point) :=
  Public I d u ∧ ¬∃x y,Public I d x ∧ Public I d y ∧ x.1<y.1 ∧ y.1<u.1 ∧
    Band I d x u ∧ Band I d y u

def exposed (I : Inputs) (d : Bool) := (I.side (!d)).toFinset.filter (Needed I d)

theorem Needed.mem (h : Needed I d z) : z∈exposed I d :=
  Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h.1,h⟩

theorem is_needed (h : z∈exposed I d) : Needed I d z := (Finset.mem_filter.mp h).2

namespace Edit

variable (e : Edit I d p L left right y)
include e

theorem backward (seen : z∈(target_).visible) (same : Band target_ d z u) :
    Band I d (origin I p z) u :=
  (e.band_origin seen).symm.trans (same.was e.legal e.away)

theorem needed (h : Needed target_ d z) : Needed I d z := by
  obtain ⟨own,hidden,u,v,a,b,lt,first,second⟩ := h
  rw [Solo.other_after] at own
  exact ⟨own,fun m => hidden (e.legal.survivors m (fun eq => e.away (eq ▸ own))),_,_,
    e.from_old a,e.from_old b,e.increasing a b lt,e.backward a.2 first,e.backward b.2 second⟩

theorem nested : exposed target_ d ⊆ exposed I d :=
  fun _ h => (e.needed (is_needed h)).mem

theorem guard_stays (h : Guard I d u) (ne : u≠p) : Guard target_ d u := by
  refine ⟨⟨keep_side h.1.1 ne,e.legal.survivors h.1.2 ne⟩,?_⟩
  rintro ⟨a,b,ma,mb,ab,bu,ga,gb⟩
  have hi := e.increasing mb ⟨keep_side h.1.1 ne,e.legal.survivors h.1.2 ne⟩ bu
  rw [show origin I p u=u by simp [origin,h.1.2]] at hi
  exact h.2 ⟨_,_,e.from_old ma,e.from_old mb,e.increasing ma mb ab,hi,
    e.backward ma.2 ga,e.backward mb.2 gb⟩

theorem guard_cases (h : Guard I d u) (same : Band I d p u) : u=p ∨ u=y := by
  have lo := e.minimum h.1 same
  rcases lo.eq_or_lt with eq|lt
  · exact Or.inl (h.1.same e.before_p eq.symm)
  have ge := e.prev.2.2.2 _ (mem_upperChain.mp h.1.2) lt
  rcases ge.eq_or_lt with eq|gt
  · exact Or.inr (h.1.same e.before_y eq.symm)
  exact False.elim (h.2 ⟨p,y,e.before_p,e.before_y,e.prev.2.2.1,gt,same,
    (e.pair e.away).symm.trans same⟩)

theorem guard_y : Guard target_ d y := by
  refine e.guard_stays ⟨e.before_y,?_⟩ (fun eq => e.prev.2.2.1.ne' (congrArg Prod.fst eq))
  rintro ⟨a,b,ma,mb,ab,by_,ga,gb⟩
  have ge := e.minimum ma ((e.pair e.away).trans ga.symm)
  exact by_.not_ge (e.prev.2.2.2 _ (mem_upperChain.mp mb.2) (ge.trans_lt ab))

theorem future (h : Needed target_ d z) (same : Band I d p z) : Band target_ d y z := by
  obtain ⟨own,hidden,u,v,a,b,lt,first,second⟩ := h
  have before := e.minimum (e.from_old a) (same.trans (e.backward a.2 first).symm)
  have high := before.trans_lt (e.increasing a b lt)
  have above := e.prev.2.2.2 _ (mem_upperChain.mp (e.from_old b).2) high
  have old : v∈I.visible := by
    by_contra no
    simp [origin,no] at high
  rw [show origin I p v=v by simp [origin,old]] at above
  have close : Band I d y v := (e.pair e.away).symm.trans
    (same.trans (second.was e.legal e.away).symm)
  have same_ : Band target_ d y v := by
    intro t wall
    refine ⟨fun m => m.trans_le above,?_⟩
    intro m
    by_cases seen : t∈I.visible
    · exact (close _ ⟨by rw [←Solo.other_after I d p L];exact wall.1,seen⟩).mpr m
    have new_ : t∈fresh_ := List.mem_filter.mpr ⟨wall.2,decide_eq_true seen⟩
    exact (e.upper List.mem_cons_self new_).1
  exact same_.trans second

end Edit

end Zig.Region

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
