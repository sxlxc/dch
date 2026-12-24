module

public import DCH.Merger.Machine.ScanPivotNativeMarchCompare
import Mathlib.Tactic

/-! Identify a packet predecessor by three pointer reads. Testing the cursor against the first handle ensures a retreat never walks into an older source segment, even when it is entirely hidden. -/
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

namespace March
variable {x z : Point} {P seen : List Point}

def Back (h : Storage) (d : Bool) (loc : Point → ℕ) (x z : Point) :=
  ∃u v,FingerTree.Code.read h (loc x) (SharedHandle.side d)=some (.ptr u) ∧
    FingerTree.Code.read h u 8=some (.ptr v) ∧ FingerTree.Code.read h v 2=some (.ptr (loc z))

structure PacketSpine (h : Storage) (J : Inputs) (d : Bool) (loc : Point → ℕ) (L : List Point) : Prop where
  members : ∀q∈L,q∈J.points
  unique : (L.map loc).Nodup
  back : ∀P z x tail,L=P++z::x::tail → Back h d loc x z

theorem packet_spine (st : Staged w J dir l r A B loc seen)
    (shape : cells d A B=pre++xs++post) (points : xs.map Cell.point=L)
    (facts : Clip.PacketFacts h J d loc L) : PacketSpine w.heap J d loc L := by
  refine ⟨facts.members,facts.unique,?_⟩
  intro P z x tail eq
  obtain ⟨a,b,cut,_,rest⟩ := List.map_eq_append_iff.mp (points.trans eq)
  obtain ⟨v,ys,split,vp,more⟩ := List.map_eq_cons_iff.mp rest
  obtain ⟨u,rest',after,up,_⟩ := List.map_eq_cons_iff.mp more
  have chain : cells d A B=(pre++a++[v])++u::(rest'++post) := by simp [shape,cut,split,after]
  have here : u∈cells d A B := chain ▸ List.mem_append_right _ List.mem_cons_self
  have prior : v∈cells d A B := chain ▸ List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  have thread : Thread w.heap (headers l r d) (cells d A B) := by
    cases d <;> first | exact st.roots.leftSource | exact st.roots.rightSource
  have pos := Position.fromThread (chain ▸ thread)
  obtain ⟨_,valid⟩ := (st.refs _ (List.mem_map_of_mem (Retained.side_in here))).1
  have own := valid.shell d
  rw [occurrence_side,partner_eq (Clip.ordered st d) here] at own
  rw [←vp,←up]
  exact ⟨u.addr,v.addr,own,by simpa [word] using pos.before,
    (st.stable.rows _ (List.mem_map_of_mem (Retained.side_in prior))).1⟩

def previous (d : Bool) : Small := .branch (.equal 4 9) (assign (.clear 7))
  (.seq (load 4 (SharedHandle.side d) 7) (.seq (load 7 8 7) (load 7 2 7)))

theorem previous_exec (spine : PacketSpine s.heap J d loc L)
    (prefix_ : ∃tail,L=P++x::tail) (last : s.reg 4=.ptr (loc x)) (first : s.reg 9=Publish.encode loc L.head?) :
    ∃t,(previous d).exec s=some t ∧ Tangent.Frame s t ∧ t.reg 1=s.reg 1 ∧ t.reg 2=s.reg 2 ∧
      t.reg 7=Publish.encode loc P.getLast? := by
  obtain ⟨tail,eq⟩ := prefix_
  cases P using List.reverseRecOn with
  | nil =>
    refine ⟨s.put 7 .nil,?_,⟨rfl,?_⟩,rfl,rfl,rfl⟩
    · simp [previous,Script.exec,Comparison.target,last,first,eq,Publish.encode,assign,Atom.exec,Assignment.eval]
    · intro j hj
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl|rfl|rfl|rfl <;> rfl
  | append_singleton P z =>
    have ne : s.reg 4≠s.reg 9 := by
      have start_ := List.head?_eq_some_head (show P++[z]≠[] by simp)
      have unique := spine.unique
      rw [eq,List.map_append] at unique
      have front : L.head?=(P++[z]).head? := by rw [eq];cases P <;> rfl
      rw [last,first,front,start_]
      intro bad
      exact (List.nodup_append'.mp unique).2.2
        (List.mem_map_of_mem (List.mem_of_head? start_))
        ((Word.ptr.inj (show Word.ptr (loc x)=.ptr _ from bad)) ▸ List.mem_cons_self)
    obtain ⟨u,v,a,b,c⟩ := spine.back P z x tail (by simpa using eq)
    let m := s.put 7 (.ptr u)
    let n := m.put 7 (.ptr v)
    let t := n.put 7 (.ptr (loc z))
    have start_ : (load 4 (SharedHandle.side d) 7).exec s=some m := load_exec last a
    have middle : (load 7 8 7).exec m=some n := load_exec (i:=u) rfl b
    have final : (load 7 2 7).exec n=some t := load_exec (i:=v) rfl c
    refine ⟨t,?_,⟨rfl,?_⟩,rfl,rfl,?_⟩
    · simp [previous,Script.exec,Comparison.target,ne,start_,middle,final]
    · intro j hj
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl|rfl|rfl|rfl <;> rfl
    · simp [t,Store.put,Publish.encode]

end March

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
