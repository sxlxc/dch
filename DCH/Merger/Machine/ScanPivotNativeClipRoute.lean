module

public import DCH.Merger.Machine.ScanPivotNativeClipOperands
import Mathlib.Tactic

/-! The freshly installed chain is physically traversable from each handle to the next, using ownership, the source successor and its backlink. Its last handle is a reliable stopping mark. -/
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

namespace Clip

def Next (h : Storage) (d : Bool) (loc : Point → ℕ) (q y : Point) : Prop :=
  ∃u v,FingerTree.Code.read h (loc q) (SharedHandle.side d)=some (.ptr u) ∧
    FingerTree.Code.read h u 1=some (.ptr v) ∧ FingerTree.Code.read h v 2=some (.ptr (loc y))

def Route (h : Storage) (d : Bool) (loc : Point → ℕ) : List Point → Prop
  | [] => True
  | [_] => True
  | q::y::tail => Next h d loc q y ∧ Route h d loc (y::tail)

theorem ordered (st : Staged w J dir l r A B loc L) (d : Bool) :
    Increasing (cells d A B) := by
  have val : (cells d A B).map Cell.point=J.side d := by cases d <;> first | exact st.left | exact st.right
  have h := (BaseChain.of_canonical (st.legal.side_canonical d)).increasing
  rw [←val] at h
  exact (List.pairwise_map (f:=Cell.point) (R:=fun a b : Point => a.1<b.1)).mp h

theorem route (st : Staged w J dir l r A B loc L) (source : cells d A B=pre++xs++post) :
    Route w.heap d loc (xs.map Cell.point) := by
  have thread : Thread w.heap (headers l r d) (cells d A B) := by
    cases d <;> first | exact st.roots.leftSource | exact st.roots.rightSource
  induction xs generalizing pre with
  | nil => trivial
  | cons c xs ih =>
    cases xs with
    | nil => trivial
    | cons x ys =>
      have split : cells d A B=pre++c::x::(ys++post) := by simp [source]
      have here : c∈cells d A B := split ▸ List.mem_append_right _ List.mem_cons_self
      have later : x∈cells d A B := split ▸ List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨_,valid⟩ := (st.refs _ (List.mem_map_of_mem (Retained.side_in here))).1
      have own := valid.shell d
      rw [occurrence_side,partner_eq (ordered st d) here] at own
      have pos := Position.fromThread (split ▸ thread)
      refine ⟨⟨c.addr,x.addr,own,pos.after_,(st.stable.rows _ (List.mem_map_of_mem (Retained.side_in later))).1⟩,
        ih (pre:=pre++[c]) ?_⟩
      simp [split]

structure PacketFacts (h : Storage) (J : Inputs) (d : Bool) (loc : Point → ℕ) (L : List Point) : Prop where
  members : ∀q∈L,q∈J.points
  increasing : L.Pairwise fun x y => x.1<y.1
  unique : (L.map loc).Nodup
  path : Route h d loc L

theorem facts (update : Updated D d a w I dir l r A B es p L pre old post xs loc) :
    PacketFacts w.heap target_ d loc L := by
  have st := update.historical
  have eq : cells d first_ second_=pre++xs++post := by cases d <;> rfl
  have order := ordered st d
  rw [eq] at order
  have inc := (List.pairwise_append.mp (List.pairwise_append.mp order).1).2.1
  have valid : L.Pairwise (fun x y => x.1<y.1) := by
    rw [←update.inserts]
    exact (List.pairwise_map (f:=Cell.point) (R:=fun a b : Point => a.1<b.1)).mpr inc
  have member q (hq : q∈L) : q∈(first_++second_).map Cell.point := by
    rw [←update.inserts] at hq
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hq
    exact List.mem_map_of_mem (Retained.side_in (d:=d)
      (show c∈cells d first_ second_ from eq ▸ List.mem_append_left _ (List.mem_append_right _ hc)))
  have nd : L.Nodup := valid.imp (fun lt same => lt.ne (congrArg Prod.fst same))
  refine ⟨?_,valid,nd.map_on (fun _ hq _ hx => st.unique _ (member _ hq) _ (member _ hx)),?_⟩
  · intro q hq
    have in_ := member _ hq
    rw [List.map_append,st.left,st.right] at in_
    exact Finset.mem_union.mpr ((List.mem_append.mp in_).imp List.mem_toFinset.mpr List.mem_toFinset.mpr)
  · rw [←update.inserts]
    exact route st eq

def advance (d : Bool) : Small := .seq (load 7 (SharedHandle.side d) 7) <|
  .seq (load 7 1 7) <| .seq (load 7 2 7) (assign (.clear 2))

theorem advance_exec {q y : Point} (next : Next s.heap d loc q y) (cur : s.reg 7=.ptr (loc q)) :
    ∃t,(advance d).exec s=some t ∧ t.heap=s.heap ∧ t.reg 7=.ptr (loc y) ∧ t.reg 2=.nil ∧
      ∀j : Fin 10,j∈[0,1,4,5,9] → t.reg j=s.reg j := by
  obtain ⟨u,v,a,b,c⟩ := next
  let z := s.put 7 (.ptr u)
  let w := z.put 7 (.ptr v)
  have first : (load 7 (SharedHandle.side d) 7).exec s=some z := load_exec cur a
  have second : (load 7 1 7).exec z=some w := load_exec (i:=u) rfl b
  have third : (load 7 2 7).exec w=some (w.put 7 (.ptr (loc y))) := load_exec (i:=v) rfl c
  refine ⟨(w.put 7 (.ptr (loc y))).put 2 .nil,?_,rfl,rfl,rfl,?_⟩
  · simp only [advance,Script.exec,first,second,third,Option.bind_some]; rfl
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl <;> rfl

end Clip

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
