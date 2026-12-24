module

public import DCH.Merger.Machine.ScanPivotNativeClipCall
import Mathlib.Tactic

/-! Classify addresses independently of the proof-only handle table. This gives a persistent ownership test for external packet and public slot rows even after an arbitrary number of source edits. -/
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

namespace History
variable {C E : List Cell}

structure External (dir l r : ℕ) (A B : List Cell) (I : Inputs) (loc : Point → ℕ) (i : ℕ) : Prop where
  header : i∉[dir,l,r]
  spine : i∉addresses A B
  handles : ∀q∈I.points,loc q≠i

theorem External.preserve (e : External dir l r A B I start i) (live : i∈h.keys)
    (next : PrivateChange h A B C E I J start loc) :
    External dir l r C E J loc i := by
  refine ⟨e.header,fun member => e.spine (next.1 _ member live),?_⟩
  intro q hq eq
  obtain ⟨z,hz,name⟩ := next.2 q hq (eq ▸ live)
  exact e.handles _ hz (name.symm.trans eq)

theorem External.actual (ready : Ready m I dir l r A B es)
    (names : ∀q∈(A++B).map Cell.point,locate es q=loc q)
    (off : External dir l r A B I loc i) : i∉owned dir l r A B es := by
  intro old
  rcases List.mem_append.mp old with base|id
  · exact (List.mem_append.mp base).elim off.header off.spine
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp id
  obtain ⟨_,valid⟩ := (ready.refs e he).1
  obtain ⟨g,v,hv,_⟩ := valid.owned
  have where_ : v∈if g then B else A := by rw [←ready.side];exact List.mem_filterMap.mpr ⟨e,he,hv⟩
  have in_ : e.group.primary.point∈(A++B).map Cell.point :=
    (valid.rows _ _ hv).1 ▸ List.mem_map_of_mem (f:=Cell.point) (Retained.side_in (d:=g) where_)
  have member : e.group.primary.point∈I.points := by
    rw [List.map_append,ready.left,ready.right] at in_
    exact Finset.mem_union.mpr ((List.mem_append.mp in_).imp List.mem_toFinset.mpr List.mem_toFinset.mpr)
  exact off.handles _ member ((names _ in_).symm.trans (locate_mem ready.points he))

theorem external_of_fresh (ready : Ready m I dir l r A B es)
    (names : ∀q∈(A++B).map Cell.point,locate es q=loc q)
    (fresh : i∉owned dir l r A B es) : External dir l r A B I loc i := by
  refine ⟨fun hit => fresh (List.mem_append_left _ (List.mem_append_left _ hit)),
    fun hit => fresh (List.mem_append_left _ (List.mem_append_right _ hit)),?_⟩
  intro q hq id
  have mem := points_of_ready ready hq
  obtain ⟨e,he,_,at_⟩ := ready.item mem
  exact fresh (List.mem_append_right _ (List.mem_map.mpr ⟨e,he,at_.trans ((names _ mem).trans id)⟩))

theorem external_of_transfer (house : Stored D dir l r A B I loc h) (free : i∉h.keys) :
    External dir l r A B I loc i := by
  obtain ⟨reg,es,ready,names⟩ := house.1.expose
  refine external_of_fresh ready names ?_
  intro hi
  apply free
  simp only [owned,List.mem_append] at hi
  rcases hi with (hdr|src)|handles
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hdr
    rcases hdr with rfl|rfl|rfl
    · exact Retained.read_live ready.roots.leftHeader
    · exact Retained.read_live ready.roots.leftSource.forward.1
    · exact Retained.read_live ready.roots.rightSource.forward.1
  · simp only [addresses,List.map_append,List.mem_append] at src
    exact src.elim (ready.roots.leftSource.cells.live i) (ready.roots.rightSource.cells.live i)
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp handles
    exact Retained.read_live (ready.refs e he).2.2.1

structure Published (h : Storage) (dir l r : ℕ) (A B : List Cell) (I : Inputs)
    (loc : Point → ℕ) (p : Point) (i : ℕ) : Prop where
  external : External dir l r A B I loc i
  field : FingerTree.Code.read h i 3=some (.ptr (loc p))

structure Session (D : Physical.Directory) (h k : Storage) (dir l r : ℕ) (A B : List Cell)
    (I : Inputs) (loc : Point → ℕ) : Prop where
  resident : Stored D dir l r A B I loc k
  ext : Extends h k
  private_ : ∀i∈h.keys,External dir l r A B I loc i
  slots : ∀q∈I.visible,∃i,Published k dir l r A B I loc q i

theorem start_session (c : Init.Primed h k D I dir xs) (list : xs.map Cell.point=I.visible) :
    Session D h k dir c.l c.r c.a c.b I (locate c.entries) := by
  refine ⟨c.current,c.before.trans c.after_,?_,?_⟩
  · intro i hi
    exact external_of_fresh c.ready (fun _ _ => rfl) (fun member => c.fresh i member hi)
  · intro q hq
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (list ▸ hq)
    exact ⟨x.addr,external_of_transfer c.stored (c.output _ (List.mem_map_of_mem hx)),c.locators _ hx⟩

end History

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
